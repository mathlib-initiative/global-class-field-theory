# HerbrandG: Herbrand quotients of coinduced modules (`groupCohomology.herbrandG_coind`)

**Dependency-change proposal** `upstream/cft/0003-herbrand-coind` of global-class-field-theory (task
`gcft-201-herbrand-induced-upstream`, blueprint node `thm:herbrand-induced`) for **CFT_clean**.
Base: `e73f1a875292af6fb881aaaf89bbb1dad9bec878` (`main`, the rev pinned by global-class-field-theory).
Series: 1 commit, 1 file, +20 lines, no deletions.

## What

One new theorem in `CFT/RepresentationTheory/Homological/GroupCohomology/FiniteCyclic/HerbrandG.lean`,
next to `herbrandG_mul` and `herbrandG_eq_one_of_finite`:

```lean
theorem groupCohomology.herbrandG_coind {G : Type} [CommGroup G] [Finite G] [IsCyclic G]
    (H : Subgroup G) (A : Rep ℤ H) (hA : HerbrandGDefined A) :
    HerbrandGDefined (Rep.coind H.subtype A) ∧ herbrandG (Rep.coind H.subtype A) = herbrandG A
```

In the file, `{G : Type} [CommGroup G] [Finite G]` are the existing section variables and the theorem
binds `[IsCyclic G] (H : Subgroup G) (A : Rep ℤ H) (hA : HerbrandGDefined A)`; the elaborated type is
`Expr`-identical to the consumer's statement (checked, see *Verification*).

For `G` finite cyclic, `H ≤ G` and an `H`-module `A` whose Herbrand quotient is defined, the coinduced
`G`-module `Coind_H^G A = Rep.coind H.subtype A` has a defined Herbrand quotient, equal to `h(H, A)`.
The proof (5 lines) is Shapiro's lemma for Tate cohomology, CFT_clean's own
`TateCohomology.tateSh H A n : Ĥⁿ(G, Coind_H^G A) ≅ Ĥⁿ(H, A)`, at `n = 0` and `n = -1`: the two Tate
groups entering each Herbrand quotient are isomorphic, so finiteness transfers (`Finite.of_equiv`) and
the cardinals agree (`Nat.card_congr`). Reference: Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, 2nd ed., (1.7.4) (the Herbrand quotient) and the remark after (1.6.4) (Shapiro's lemma for
`Ĥⁿ`, all `n ∈ ℤ`, `G` finite).

The same commit adds `public import CFT.RepresentationTheory.Homological.TateCohomology.Shapiro` to the
module (it is already in `HerbrandG`'s transitive import closure, so the build graph does not change;
the direct import documents the dependency on `tateSh`) and lists the theorem in the module docstring.

## Why

global-class-field-theory formalises global class field theory by the cohomological route of NSW
(Chapter VIII). Its first-inequality chapter proves the class field axiom (8.1.1) for cyclic `L/K`
through Herbrand quotients: the `S`-idèles `J_{L,S}` and the permutation lattice inside the `S`-units
are finite products of modules coinduced from decomposition groups (`J_{L,v} ≅ Coind_{G_w}^G L_wˣ`,
`ℤ[G/G_w] ≅ Coind_{G_w}^G ℤ`), so their Herbrand quotients are products of local ones — which is exactly
`herbrandG_coind`. The statement is pure Herbrand-quotient algebra about CFT_clean's own `herbrandG`
and `tateSh`; it belongs next to `herbrandG_mul` (the global project's spec brief, §4, lists it as a
CFT_clean dependency change), and proving it downstream would duplicate CFT_clean's API.

Global nodes that need it:

* `thm:herbrand-induced` — `groupCohomology.herbrandG_coind` itself
  (`GlobalClassFieldTheory/FirstInequality/HerbrandLattice.lean`), kept `sorry` + blueprint-anchored
  downstream until the pin bump that contains this PR;
* its direct users `thm:herbrand-s-ideles` (`IsGlobalField.IdeleGroup.herbrandG_sIdelesRep`,
  `h(J_{L,S}) = ∏_{v∈S} n_v`) and `thm:herbrand-s-units` (`IsGlobalField.herbrandG_sUnitsRep`,
  `h(L_Sˣ) = (∏_{v∈S} n_v)/n`);
* through them `thm:herbrand-idele-class` (`h(C_L) = [L:K]`), `thm:first-inequality` and the rest of
  the global critical path (second inequality, `H¹(C_L) = 0`, the invariant map, the global class
  formation, Artin reciprocity, the existence theorem).

## Notes for the CFT_clean reviewer

* **`[IsCyclic G]` is not used by the proof** (Shapiro holds for every finite group; the docstring says
  so). It is kept so that the declaration is a drop-in replacement for the consumer's statement —
  global-class-field-theory deletes its own copy at the bump, same name, `Expr`-identical type — and
  because `herbrandG` is the Herbrand quotient of a *cyclic* group. If CFT_clean prefers the general
  form, dropping the binder is still a drop-in for every current caller (instance-implicit, no
  `@`-call sites downstream); say so and the adoption notes below stay valid as they are.
* **Name**: `herbrandG_coind` follows `herbrandG_mul` / `herbrandG_eq_one_of_finite`; `coind` matches
  Mathlib's `Rep.coind` and `groupCohomology.coindIso`.
* **Debt**: no `sorry`/`admit`/`native_decide`, no new `set_option`, `erw`, `attribute` line or module,
  no existing declaration or signature changed. The new theorem is an `OK` row of
  `dashboard/tools/seamcheck.py` (no seam). Dashboard metrics are unchanged (strict 792,
  respectTransparency 431 — `python3 dashboard/generate.py` on the patched tree moves only the
  `Generated <date> at <HEAD>` stamp). The dashboard is deliberately **not** regenerated inside the
  series: that stamp sits in the 5.9 MB single-line JSON payload of `dashboard/index.html`, so a
  regeneration commit turns this 4.7 kB patch into an 11.9 MB one for a date change; please regenerate
  at merge, per the CFT_clean convention.
* **Statement headers**: the detector reports exactly 1 line, the `+theorem herbrandG_coind …` header
  of the new declaration (an addition, no existing header is touched).

## Verification (worker side, scratch clone of CFT_clean at the base rev + this series)

1. `lake build CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG` — green,
   no warning in `HerbrandG.lean` (Mathlib standard linter set on, as in the lakefile).
2. `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 4 --out … CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG`
   (in the kept `upstream_check.sh` scratch below) — 11 theorems checked (10 before the patch), 7 `OK`
   including `herbrandG_coind`, 4 `FAIL` rows that pre-exist the patch (`normEnd_apply`,
   `normCoinvariants_mk_coe`, `natCard_tateCohomology_zero_eq`, `natCard_tateCohomology_negOne_eq`),
   all `upstream`-only (`hidden_needs_ours: 0`).
3. `#print axioms groupCohomology.herbrandG_coind` — `[propext, Classical.choice, Quot.sound]`.
4. Statement identity: with the imports of the consumer module, the consumer's statement typed verbatim
   is closed by `herbrandG_coind H A hA`, and the two declarations' types are `Expr`-equal (`==`:
   `true`).
5. `bash scripts/upstream_check.sh cft upstream/cft/0003-herbrand-coind` (global repo; CFT_clean's own
   gate on a scratch of the pinned rev with this series applied) — `PASS`, final block at the end.

## Adoption at the pin bump (global-class-field-theory; operator)

Same-named declarations in both repositories break the build — compiling the consumer module unchanged
against the patched CFT_clean gives

```
HerbrandLattice.lean:61:8: error: `groupCohomology.herbrandG_coind` has already been declared
```

so the pin bump that brings this PR in must land **in the same commit** as:

1. the diff below: delete the local `groupCohomology.herbrandG_coind` (its `sorry` included) and its
   module-docstring entries from `GlobalClassFieldTheory/FirstInequality/HerbrandLattice.lean` (the
   module already imports `CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG`,
   so the upstream theorem is in scope for every user), and mark `thm:herbrand-induced` `\leanok`
   (statement and proof) in `blueprint/src/content.tex` — its `\lean{groupCohomology.herbrandG_coind}`
   stays: the upstream name is the same, so `scripts/blueprint_dag_check.py --lean` finds it in the
   pinned build;
2. `python3 scripts/sorry_census.py --set-baseline` — the census falls by 1 (the deleted `sorry`);
3. delete this proposal directory `upstream/cft/0003-herbrand-coind/` (no longer open) and regenerate
   `dashboard/SUMMARY.md` (`python3 dashboard/generate.py`; open proposals −1);
4. `\leanok` sweep: no other node becomes axiom-clean by this bump alone (`thm:herbrand-s-ideles`,
   `thm:herbrand-s-units` are still sorried); downstream task files that recorded the pending-upstream
   inheritance from `gcft-201-herbrand-induced-upstream` drop that note;
5. `bash scripts/global-cft-gate.sh` → `GLOBAL-CFT GATE PASS`.

The diff applies (`git apply --check`) to the global tree as committed with this proposal. Checked
against the patched CFT_clean with the global lakefile's Lean options: the post-adoption
`HerbrandLattice.lean` compiles (its only message is the `declaration uses 'sorry'` notice of
`groupCohomology.herbrandG_eq_of_isZLattice`, owned by `gcft-205-lattice-herbrand-upstream`). If that
file has changed by the time of the bump (e.g. by the adoption of `gcft-205`'s proposal), re-cut the
diff by the same rule: delete the declaration and its docstring entries, `\leanok` the node.

```diff
--- a/blueprint/src/content.tex
+++ b/blueprint/src/content.tex
@@ -1538,14 +1538,15 @@
 \begin{theorem}[Herbrand quotients of coinduced modules]
 \label{thm:herbrand-induced}
 \lean{groupCohomology.herbrandG_coind}
+\leanok
 \uses{def:herbrand, def:tate-toolkit}
 For $G$ finite cyclic, $H\le G$ and an $H$-module $A$ with $h(H,A)$ defined,
 $h(G,\mathtt{Rep.coind}\ H.\mathtt{subtype}\ A)=h(H,A)$. (NSW (1.7.4) with the Tate form of Shapiro's
-lemma, the remark after (1.6.4). Dependency change for CFT\_clean, filed as
-\texttt{upstream/cft/0003-herbrand-coind}: the same statement, proved, in CFT\_clean's
-\texttt{FiniteCyclic/HerbrandG.lean}; the local declaration is deleted at the pin bump.)
+lemma, the remark after (1.6.4). CFT\_clean, \texttt{FiniteCyclic/HerbrandG.lean}, landed from the
+dependency change \texttt{upstream/cft/0003-herbrand-coind}.)
 \end{theorem}
 \begin{proof}
+\leanok
 Shapiro in degrees $0$ and $-1$ (\texttt{TateCohomology.tateSh}).
 \end{proof}
 
--- a/GlobalClassFieldTheory/FirstInequality/HerbrandLattice.lean
+++ b/GlobalClassFieldTheory/FirstInequality/HerbrandLattice.lean
@@ -10,13 +10,12 @@
 public import Mathlib.Algebra.Module.ZLattice.Basic
 
 /-!
-# Herbrand quotients of coinduced modules and of lattices
+# Herbrand quotients of lattices
 
-Two pieces of pure Herbrand-quotient algebra for a finite cyclic group `G` (NSW I §7): the
-Herbrand quotient of a coinduced module equals that of the module it is coinduced from (Shapiro in
-degrees `0` and `-1`), and two `G`-stable full lattices in the same real representation have the
-same Herbrand quotient (they are commensurable up to isomorphism, finite modules have `h = 1`, and
-`h` is multiplicative).
+Pure Herbrand-quotient algebra for a finite cyclic group `G` (NSW I §7): two `G`-stable full
+lattices in the same real representation have the same Herbrand quotient (they are commensurable up
+to isomorphism, finite modules have `h = 1`, and `h` is multiplicative). Its companion, the
+Herbrand quotient of a coinduced module, is CFT_clean's `groupCohomology.herbrandG_coind`.
 
 ## Main definitions
 
@@ -24,16 +23,18 @@
 
 ## Main statements
 
-* `groupCohomology.herbrandG_coind`: `h(G, Coind_H^G A) = h(H, A)`.
 * `groupCohomology.herbrandG_eq_of_isZLattice`: `h(M₁) = h(M₂)` for lattices spanning the same real
   representation.
 
 ## Implementation notes
 
-This file formalises the nodes `thm:herbrand-induced` and `def:lattice-herbrand` of blueprint
-chapter `chap:first-inequality` (hard node 3). Both are dependency-change candidates for CFT_clean
-(spec brief §4). The lattice statement is phrased with two `ℤ`-representations `A`, `B` embedded
-equivariantly in a real representation `V` with images full `ℤ`-lattices.
+This file formalises the node `def:lattice-herbrand` of blueprint chapter `chap:first-inequality`
+(hard node 3), a dependency-change candidate for CFT_clean (spec brief §4). Its companion node
+`thm:herbrand-induced` is CFT_clean's `groupCohomology.herbrandG_coind`
+(`FiniteCyclic/HerbrandG.lean`, imported above), landed from the dependency change
+`upstream/cft/0003-herbrand-coind`. The lattice statement is phrased with two
+`ℤ`-representations `A`, `B` embedded equivariantly in a real representation `V` with images full
+`ℤ`-lattices.
 
 ## References
 
@@ -42,7 +43,7 @@
 
 ## Tags
 
-Herbrand quotient, coinduced module, lattice, cyclic group
+Herbrand quotient, lattice, cyclic group
 -/
 
 @[expose] public section
@@ -51,18 +52,6 @@
 
 namespace groupCohomology
 
-/-- **Herbrand quotients of coinduced modules**: for `G` finite cyclic, `H ≤ G` and an `H`-module
-`A` with defined Herbrand quotient, `h(G, Coind_H^G A) = h(H, A)` (Shapiro in degrees `0` and
-`-1`, `TateCohomology.tateSh`). (NSW (1.7.4) with the Tate form of Shapiro's lemma, the remark
-after (1.6.4).) Pending dependency change: the proposal `upstream/cft/0003-herbrand-coind/` adds
-this exact statement, proved, to CFT_clean's `FiniteCyclic/HerbrandG.lean`; this declaration stays
-`sorry` until the pin bump, which deletes it (its README spells out the adoption diff). -/
--- blueprint: thm:herbrand-induced
-theorem herbrandG_coind {G : Type} [CommGroup G] [Finite G] [IsCyclic G] (H : Subgroup G)
-    (A : Rep ℤ H) (hA : HerbrandGDefined A) :
-    HerbrandGDefined (Rep.coind H.subtype A) ∧ herbrandG (Rep.coind H.subtype A) = herbrandG A :=
-  sorry
-
 /-- **Herbrand quotients of lattices**: for `G` finite cyclic acting `ℝ`-linearly on a
 finite-dimensional real vector space `V`, and two `G`-modules `A`, `B` embedded `G`-equivariantly
 in `V` as full `ℤ`-lattices, both Herbrand quotients are defined and `h(G, A) = h(G, B)`. (Proof of
```

## `upstream_check.sh` result

`bash scripts/upstream_check.sh cft upstream/cft/0003-herbrand-coind`, run from the
global-class-field-theory worktree of task `gcft-201-herbrand-induced-upstream` on 2026-11-21
(CFT_clean's own gate on a scratch clone of the pinned rev with this series applied by `git am`):

```
UPSTREAM CHECK cft upstream/cft/0003-herbrand-coind: PASS
  gate              : PASS (lake build: Build completed successfully)
  warnings (CFT/)   : 7 (unexpected: 0; documented residuals: 7)
  banned tokens     : 0 (sorry/admit/native_decide on added lines)
  dashboard strict  : 792 -> 792 (unpatched -> patched)
  dashboard files   : dashboard NOT regenerated by the patch (CFT_clean convention: dashboard moves with every PR) — informational
  STATEMENT-HEADERS CHANGED: 1
  patch           : 1 commit(s), 1 file(s), base e73f1a875292
  scratch         : /tmp/global-cft/scratch/upstream-cft-898739-0003-herbrand-coind (kept for inspection)
  logs            : /tmp/global-cft/scratch/upstream-cft-898739-0003-herbrand-coind.logs
```
