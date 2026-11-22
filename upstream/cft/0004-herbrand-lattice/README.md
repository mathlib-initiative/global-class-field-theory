feat(FiniteCyclic): Herbrand quotients of lattices in a real representation

## What

A new module `CFT/RepresentationTheory/Homological/GroupCohomology/FiniteCyclic/HerbrandLattice.lean`
(sibling of `FiniteCyclic/HerbrandG.lean`) with one public theorem,
`groupCohomology.herbrandG_eq_of_isZLattice`: for a finite cyclic group `G` acting `ℝ`-linearly on a
finite-dimensional real vector space `V`, and two `G`-modules `A`, `B` embedded `G`-equivariantly in
`V` as full `ℤ`-lattices, both Herbrand quotients are defined and `h(G, A) = h(G, B)`.

Pure Herbrand-quotient algebra on top of CFT_clean's own `herbrandG`, `HerbrandGDefined`,
`herbrandG_mul`, `herbrandG_eq_one_of_finite`, `chi0`/`span_chi0` and
`TateCohomology.finite_tateCohomology`; no new definitions, no `set_option`, no `erw`, no `change`,
no `sorry`. Axioms of the new theorem: `propext`, `Classical.choice`, `Quot.sound`.

The series has two commits: the Lean change, then CFT_clean's own bookkeeping (a `TechDebt.md`
§G-entry and the regenerated dashboard), because CFT_clean's maintenance protocol requires that
"dashboard + TechDebt.md move with every PR".

## Why — which global nodes need it

global-class-field-theory, blueprint chapter `chap:first-inequality` (hard node 3 of
`docs/spine-brief.md`):

- `def:lattice-herbrand` — Lean `groupCohomology.herbrandG_eq_of_isZLattice`, currently an anchored
  `sorry` in `GlobalClassFieldTheory/FirstInequality/HerbrandLattice.lean` with exactly this statement.
- its user `thm:herbrand-s-units` (`IsGlobalField.herbrandG_sUnitsRep`: `h(G, L_Sˣ) = (∏_{v∈S} n_v)/n`,
  comparing the `S`-unit lattice with `⊕_{v∈S} Ind_{G_w}^G ℤ` inside `ℝ^{S_L}`), and through it
  `thm:herbrand-idele-class` (`h(G, C_L) = [L:K]`), `thm:first-inequality` and everything downstream of
  the first inequality (NSW (8.1.1)).

The spine brief (§4, CFT_clean row) lists `herbrandG_eq_of_isZLattice` as a dependency-change candidate:
it mentions no field, only finite cyclic groups, `Rep ℤ G` and lattices, so it belongs next to
`herbrandG_mul` in CFT_clean rather than in the global repository.

## Exact Lean statement

Identical to the anchored global declaration (checked: the `pp.all` renderings of the two types,
elaborated in the respective build environments, are byte-identical):

```lean
namespace groupCohomology

theorem herbrandG_eq_of_isZLattice {G : Type} [CommGroup G] [Finite G] [IsCyclic G] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (A B : Rep ℤ G) (i : A →ₗ[ℤ] V) (j : B →ₗ[ℤ] V) (hi : Function.Injective i)
    (hj : Function.Injective j) (hiρ : ∀ g a, i (A.ρ g a) = ρ g (i a))
    (hjρ : ∀ g b, j (B.ρ g b) = ρ g (j b)) [DiscreteTopology (LinearMap.range i)]
    [DiscreteTopology (LinearMap.range j)] [IsZLattice ℝ (LinearMap.range i)]
    [IsZLattice ℝ (LinearMap.range j)] :
    HerbrandGDefined A ∧ HerbrandGDefined B ∧ herbrandG A = herbrandG B
```

## CFT_clean files touched

`series.patch` holds two commits on base `e73f1a875292` and touches 6 files.

**Commit 1 `7de16a5c8`**, `feat(FiniteCyclic): Herbrand quotients of lattices in a real
representation`, is the Lean change. It is byte-identical to the commit reviewed at both global reviews:
same commit hash, same message, same diff (only the mbox `Subject:` now reads `[PATCH 1/2]`).

- `CFT/RepresentationTheory/Homological/GroupCohomology/FiniteCyclic/HerbrandLattice.lean` — new
  (292 lines; imports `FiniteCyclic.HerbrandG`, `TateCohomology.Annihilation`,
  `Mathlib.Algebra.Module.ZLattice.Basic`, `Mathlib.Algebra.MvPolynomial.Funext`,
  `Mathlib.LinearAlgebra.Matrix.ToLinearEquiv`).
- `CFT/RepresentationTheory/Homological/GroupCohomology/FiniteCyclic.lean` — the aggregator imports
  the new module (no module imports this aggregator, so no cycle; the default target globs `CFT.+`).
- `tasks/sources/reshaped_modules.json` — the new module is recorded under `new_modules`
  (path → reason), as PORT_STANDARD rule 5 / `scripts/port_gate_check.py` require for a CFT module
  with no port-source counterpart.

**Commit 2**, `docs(debt): G45 HerbrandLattice ledger entry; dashboard regenerated`, is CFT_clean's
own bookkeeping for commit 1.

- `TechDebt.md` — a new entry **§G45** in Part G, after §G43, in the shape of §G44. It records:
  - what was added: the module, the public theorem and its 7 `private` helpers, the aggregator
    import and the `new_modules` record;
  - debt-neutral figures from the check: strict 792 → 792, `respectTransparency` 431 → 431, `erw`
    170 and soft `change` 1688 unchanged, warnings 7 → 7 (the documented §C25/§C27 residuals, none
    new), banned tokens 0;
  - additive: 8 `+` declaration headers and 0 `-`, so no existing statement changed;
  - axioms `[propext, Classical.choice, Quot.sound]`;
  - 0 `set_option`/`erw`/`change`, and one `convert` across the `Rep ℤ` diamond (CFT_clean's own
    §16 bridge, `convert inferInstance; exact Subsingleton.elim _ _`);
  - provenance: `def:lattice-herbrand`, NSW proof of (8.1.1); verification; disposition.
- `dashboard/SUMMARY.md`, `dashboard/index.html` — regenerated at the Lean commit
  (`python3 dashboard/generate.py` run with HEAD = commit 1, full CFT_clean history from the mirror):
  - the stamp moves to `7de16a5c8` and `totalModules` goes 1267 → 1268;
  - the blast radius rises by 1 on the 118 debt-carrying modules that the new module imports
    transitively (21 rows of `SUMMARY.md`'s level table);
  - no count moves (strict 792, `respectTransparency` 431).

  Regenerating at commit 2 instead changes only the head stamp (1 line of `SUMMARY.md`, 2 of
  `index.html`).

**The §G number is §G45, and it is provisional.** The worker brief numbers the entry after the
highest §G on CFT_clean's *current* `main`. That is §G44: proposal 0003 landed there as PR #62
(`822d37df`, merged after this series' base). This is why the entry is §G45 rather than the §G44
anticipated at the second review. The host still renumbers at PR cut if another entry lands first.
The base ends at §G43, so the `TechDebt.md` hunk applies cleanly on the base but needs a 3-way
resolution against current `main` (both insert after §G43). The dashboard hunks likewise conflict
with #62's stamp, so regenerate after resolving.

**`dashboard/index.html` is carried as a git binary delta.** The series was cut with
`git format-patch --binary e73f1a875292 --stdout` in a scratch whose local `.git/info/attributes`
holds `dashboard/index.html -diff`. That file belongs to neither repository and is not part of the
series. The plain-text cut of the same two commits has two problems, both measured:

- `index.html` consists of two lines, each a ~5.9 MB JSON blob, so a text diff makes `series.patch`
  11.9 MB. With the binary delta it is 67 KB.
- The check's banned-token scan counts every added line of the patch, not only Lean lines. The
  regenerated JSON line contains the word `sorry` 48 times: CFT_clean's own dashboard data, such as
  resolved `sorry::…` item keys. The plain-text cut therefore fails the check with
  `banned tokens: 1`.

The `.lean`, `TechDebt.md` and `SUMMARY.md` hunks stay plain text and are fully scanned (0 hits).
`git am --3way` applies the delta exactly: on a fresh checkout of the base, the resulting tree equals
the scratch's (`db276d10…`), and `index.html` is byte-identical.

**The check's `dashboard files` line is informational.** It still prints "dashboard NOT regenerated
by the patch" for two reasons. The generator stamps HEAD's hash, and `git am` re-creates the commits
with new hashes. Also, the check runs the generator at the series' tip rather than at the Lean commit.
So that line cannot certify a dashboard that carries a stamp. The reviewer verifies the dashboard
from the series' content instead: regenerating at the applied tip changes only the stamp.

## Proof

`A`, `B` are free of rank `d = dim V` (`ZLattice.rank`, `Module.finBasisOfFinrankEq`). In `ℤ`-bases
`a`, `b` of `A`, `B` whose images are `ℝ`-bases of `V` (`Basis.ofZLatticeBasis`) the actions are integral
matrices `R_A(g)`, `R_B(g)`, and the change-of-basis matrix `P` is invertible with
`P R_A(g) = R_B(g) P`. The integral polynomial `p(X) = det (∑_{g∈G} R_B(g) X R_A(g⁻¹))` in the entries
of `X` takes the value `#G ^ d * det P ≠ 0` at `X = P`, so `p ≠ 0` and (`ℤ` infinite,
`MvPolynomial.funext`) `p(Z) ≠ 0` for some integral matrix `Z`. Then `Y = ∑_g R_B(g) Z R_A(g⁻¹)` is an
integral matrix with `det Y ≠ 0` and `Y R_A(g) = R_B(g) Y`: `Matrix.toLin a b Y` is an injective
`G`-map `f : A → B` (`Matrix.exists_mulVec_eq_zero_iff`) with `f ∘ toLin b a (adjugate Y) = det Y`, so
`B ⧸ f(A)` is finitely generated and killed by `det Y`, hence finite. `herbrandG_mul` on
`0 → A → B → B ⧸ f(A) → 0` and `herbrandG_eq_one_of_finite` give `h(B) = h(A)`; both quotients are
defined by `TateCohomology.finite_tateCohomology`. This is the classical "`ℚ ⊗ A ≅ ℚ ⊗ B` because they
are isomorphic over `ℝ` and `det` is a nonzero polynomial" argument carried out on integral matrices,
so no extension of scalars is needed. The public theorem has a 6-line proof; seven `private` helpers
(each proof under 40 lines) carry the steps.

## Verification

`bash scripts/upstream_check.sh cft upstream/cft/0004-herbrand-lattice` (global-class-field-theory,
CFT_clean pinned at `e73f1a875`). This final block is from the run of 2026-11-22 on the two-commit
series (Lean commit + bookkeeping commit):

```
UPSTREAM CHECK cft upstream/cft/0004-herbrand-lattice: PASS
  gate              : PASS (lake build: Build completed successfully)
  warnings (CFT/)   : 7 (unexpected: 0; documented residuals: 7)
  banned tokens     : 0 (sorry/admit/native_decide on added lines)
  dashboard strict  : 792 -> 792 (unpatched -> patched)
  dashboard files   : dashboard NOT regenerated by the patch (CFT_clean convention: dashboard moves with every PR) — informational
  STATEMENT-HEADERS CHANGED: 8
  patch           : 2 commit(s), 6 file(s), base e73f1a875292
  scratch         : deleted (KEEP_SCRATCH=1 keeps it; the evidence is in the logs dir below)
  logs            : /tmp/global-cft/scratch/upstream-cft-2342139-0004-herbrand-lattice.logs
```

The build ran 10692 jobs. The new module built with 0 warnings, and the 7 `warning: CFT/…` lines are
the documented residuals. The `dashboard files` line is informational, as explained under *CFT_clean
files touched*: the check re-created the commits as `6193162c`/`cc47d213` and stamped the tip.

Note on the `STATEMENT-HEADERS CHANGED` line: the 8 lines of the header detector's log
(`<logs>/statement-headers.txt`) are all additions (`+`) in the new module — the public
`herbrandG_eq_of_isZLattice` and its seven `private` helpers. No existing header is removed or edited
(no existing statement changes). The bookkeeping commit touches no `.lean` file, so the count is the
same as for the Lean commit alone. The first run (2026-11-21) printed `0` on this line because of a
since-fixed subshell bug in the global repo's `scripts/upstream_gate_lib.sh`; its detector log listed
the same 8 additions.

## Adoption diff for the pin bump (global-class-field-theory)

The bump must land together with this adoption, since a same-named declaration in both repositories
breaks the build.

1. `GlobalClassFieldTheory/FirstInequality/HerbrandLattice.lean` — import the new module and delete the
   local declaration (its anchor comment and docstring included):

   ```diff
    public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
    public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG
   -public import Mathlib.Algebra.Module.ZLattice.Basic
   +public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandLattice
   ```

   ```diff
   -/-- **Herbrand quotients of lattices**: for `G` finite cyclic acting `ℝ`-linearly on a
   -… (whole docstring) … -/
   --- blueprint: def:lattice-herbrand
   -theorem herbrandG_eq_of_isZLattice {G : Type} [CommGroup G] [Finite G] [IsCyclic G] {V : Type}
   -    … (statement as above) … :
   -    HerbrandGDefined A ∧ HerbrandGDefined B ∧ herbrandG A = herbrandG B :=
   -  sorry
   ```

   and in the module docstring move `groupCohomology.herbrandG_eq_of_isZLattice` from "Main statements"
   to "Implementation notes" as "provided by CFT_clean
   (`CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandLattice`)". Callers keep
   the name `groupCohomology.herbrandG_eq_of_isZLattice` unchanged (same namespace, same statement), so
   no downstream file changes.
2. `blueprint/src/content.tex`, node `def:lattice-herbrand` — keep `\lean{groupCohomology.herbrandG_eq_of_isZLattice}`
   (now the CFT_clean name), mark the statement and its `proof` `\leanok`, and replace
   "Dependency-change candidate for CFT\_clean" by "CFT\_clean, `FiniteCyclic/HerbrandLattice.lean`".
   No other node becomes axiom-clean by this alone: the user `thm:herbrand-s-units` still has its own
   sorries (tasks gcft-206/207/208), so the `\leanok` sweep stops at `def:lattice-herbrand`.
3. Ratchet: the census falls by 1 (`python3 scripts/sorry_census.py --set-baseline`); remove the
   proposal directory `upstream/cft/0004-herbrand-lattice/` (it is no longer open) and regenerate the
   dashboard (`python3 dashboard/generate.py`); then `bash scripts/global-cft-gate.sh`.
