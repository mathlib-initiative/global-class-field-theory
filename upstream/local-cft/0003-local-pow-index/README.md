feat(Existence/Kummer): the index of n-th powers, [Kˣ : Kˣⁿ] = n · #μ_n(K) · q^{v_K(n)}

## What

This PR adds the exact index of the subgroup of `n`-th powers of a nonarchimedean local field,
sharpening `LocalField.finiteIndex_range_powMonoidHom` (finiteness, already in local-cft). The new
theorem sits next to it in `LocalClassFieldTheory/Existence/Kummer.lean`:

```lean
namespace LocalField
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
open ValuativeRel

-- blueprint: thm:pow-subgroup-index
theorem index_range_powMonoidHom (n : ℕ) (hn : (n : K) ≠ 0) :
    (powMonoidHom n : Kˣ →* Kˣ).range.index =
      n * Nat.card (rootsOfUnity n K) *
        Nat.card (IsLocalRing.ResidueField (valuation K).integer) ^
          (addVal K (Additive.ofMul (Units.mk0 (n : K) hn))).toNat
```

That is, `[Kˣ : Kˣⁿ] = n · #μ_n(K) · q^{v_K(n)}` with `q = #𝓀[K]`, i.e. `n · #μ_n(K) / |n|_K` for
the normalised absolute value `|n|_K = q^{-v_K(n)}`. (In characteristic `p` the hypothesis says
`p ∤ n`, so `v_K(n) = 0` and the index is `n · #μ_n(K)`.) The statement is character-for-character
the one of global-class-field-theory's `GlobalClassFieldTheory/SecondInequality/LocalIndices.lean`.
The two elaborated types are equal as `Expr`s: a probe that imports the patched local-cft states
the global text as `Test.index_range_powMonoidHom := LocalField.index_range_powMonoidHom K n hn`,
and the two types compare `==`.

The PR adds seven declarations, all proved and axiom-clean (`propext`, `Classical.choice`,
`Quot.sound`):

| declaration | statement |
|---|---|
| `LocalField.index_range_powMonoidHom` | the formula above |
| `LocalField.index_range_powMonoidHom_eq_mul_index_integerUnits` | `[Kˣ : Kˣⁿ] = n · [𝒪_Kˣ : 𝒪_Kˣⁿ]` (any `n : ℕ`) |
| `LocalField.index_range_powMonoidHom_integerUnits` | `[𝒪_Kˣ : 𝒪_Kˣⁿ] = #(𝒪_K / n𝒪_K) · #μ_n(𝒪_K)` for `(n : K) ≠ 0` |
| `LocalField.natCard_rootsOfUnity_integer` | `#μ_n(𝒪_K) = #μ_n(K)` for `n ≠ 0` |
| `Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker` | for `f : G →* G`, `H` normal of finite index with `f(H) ≤ H`: `[G : f(G)] = [H : f(H)] · [ker f : ker f ⊓ H]` |
| `IsDiscreteValuationRing.natCard_quotient_span_singleton` | in a DVR, `#(R / xR) = #(R / 𝔪)^{v(x)}` for `x ≠ 0` |
| `one_add_mul_pow_succ` | `(1 + c y)ⁿ⁺¹ = 1 + (n + 1) c y + c² h(y)`, `h = X² ∑_{i<n} C(n+1, i+2) cⁱ Xⁱ` |

The last three are general (group theory, discrete valuation rings, commutative rings) and need no
local field. `one_add_mul_pow_succ` is the binomial expansion that `exists_forall_exists_pow_eq`
used to prove inline as `hbinom`; that proof now calls the lemma. Its statement does not change.

## Proof

The proof compares the Herbrand quotients `[G : Gⁿ] / #G[n]` of the `n`-th power map. It needs no
`p`-adic logarithm.

1. `Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker` comes from `Subgroup.index_map`,
   `relIndex_mul_index` and `relIndex_sup_left`, cancelling `[G : H ⊔ ker f] ≠ 0`.
2. `[Kˣ : Kˣⁿ] = n [𝒪_Kˣ : 𝒪_Kˣⁿ]`. The subgroup `Kˣⁿ` is the intersection of the kernels of
   `ψ₁ : y ↦ v_K(y) mod n` and `ψ₂ : y ↦ y π^{-v_K(y)} mod 𝒪_Kˣⁿ`. The map `ψ₁` is onto `ℤ/n`, and
   `ψ₂` maps `ker ψ₁` onto `𝒪_Kˣ/𝒪_Kˣⁿ`. Both maps are built from `LocalField.addVal` and
   `LocalField.unitPart`.
3. Let `c = nπ`, `V = ker(𝒪_Kˣ → (𝒪_K/c)ˣ) = 1 + c𝒪_K` and `W = 1 + nc𝒪_K`. Then:
   * by `one_add_mul_pow_succ`, `(1 + cy)ⁿ = 1 + nc (y + π h(y))` with `h(y) ∈ y²𝒪_K`. So the
     `n`-th power map sends `V` into `W`, and it is injective on `V`: if `y + π h(y) = 0` then
     `y (1 + π y g(y)) = 0`, so `y = 0`;
   * the power map sends `V` onto `W`: solve `y = t - π h(y)` with
     `IsAdicComplete.exists_eq_add_mul_eval`;
   * the map `1 + cy ↦ y mod n` is a homomorphism `V → 𝒪_K/n𝒪_K`, because `c ∈ n𝒪_K`. It is onto,
     with kernel `W`, so `[V : W] = #(𝒪_K/n𝒪_K)`;
   * `V` has finite index, because `#(𝒪_K/c𝒪_K) = q^{v(c)}` is finite.

   Step 1 then gives `[𝒪_Kˣ : 𝒪_Kˣⁿ] = [V : W] · #μ_n(𝒪_K)`.
4. The roots of unity of `K` have valuation `0`, so they are units of `𝒪_K`. Also
   `n𝒪_K = 𝔪^{v(n)}`, so `#(𝒪_K/n𝒪_K) = q^{v_K(n)}` by Mathlib's `cardQuot_pow_of_prime`.

## Why (global class field theory)

global-class-field-theory proves the second inequality algebraically, by Chevalley's Kummer-theory
argument (NSW (8.1.1), hard node 5 of its spine brief). The index computation needs
`[K_vˣ : K_vˣᵖ] = p · #μ_p(K_v) / |p|_v` at the places of `S`. Blueprint nodes:

* `thm:local-pow-index`. Its declaration `LocalField.index_range_powMonoidHom` is sorried there,
  anchored, with this exact statement (task gcft-227). This PR proves it. The place-level corollary
  `IsGlobalField.Place.index_range_powMonoidHom` (task gcft-228) reduces finite places to it.
* Users: `thm:s-ideles-pow-index`, `[J_{K,S} : E_S] = ∏_{v∈S} [K_vˣ : K_vˣᵖ] = p^{2s}` (gcft-232).
  Through it: `thm:chevalley-units-intersection` (gcft-233), `thm:kummer-norm-group` (gcft-234)
  and `thm:second-inequality-kummer` (gcft-238). After those come the second inequality
  (gcft-241–243) and everything that depends on it: `H¹(C_L) = 0`, the global invariant map, the
  formation module, Artin reciprocity and the existence theorem.

## Files touched (local-class-field-theory)

The series has two commits. The first is the feature. The second is local-cft's own ledger entry:
local-cft moves `dashboard/` and `TechDebt.md` with every PR (its `TechDebt.md` Part I §3 step 4),
so the PR carries that entry itself.

* `LocalClassFieldTheory/Existence/Kummer.lean` (+273 −17, first commit): the seven declarations;
  the binomial step of `exists_forall_exists_pow_eq` now calls `one_add_mul_pow_succ` (statement
  unchanged); the module docstring is updated.
* `blueprint/src/content.tex` (+41 −1, first commit): new node `thm:pow-subgroup-index`
  (`\leanok`, statement and proof), and `one_add_mul_pow_succ` added to the `\lean{}` list of
  `thm:units-pow-hensel`. `scripts/blueprint_uses_walk.py` passes: each new declaration's edges
  are `same-node` or `direct`, and there are 0 real unreachable pairs. The PDF blueprint builds
  (33 pages, was 32) with no undefined control sequence and no undefined reference.
* `TechDebt.md` (+62, second commit, `docs(debt): Part III entry for the index of n-th powers …`):
  a dated Part III entry, appended at the end of Part III after the 2026-11-20 dependency-bump
  entry, in the shape of local-cft's review entries. It has a *Placement* line, then **Scope**
  (the seven theorems, the `hbinom` factoring, the blueprint nodes, the global node that needs
  the result), **Gate** (the figures of the run below), **Mirror** (no row moves; `SUMMARY.md`
  regenerates byte-identical) and **Debt added / Removed / Net delta** (none; strict 0 → 0, soft
  6 → 6; frontier 0 → 0; `annotations.json` unchanged).

No other file changes. `dashboard/SUMMARY.md` regenerates identically (0 sorries, 0 strict debt,
23 modules). local-cft's gate check (2b) regenerates it and fails on any difference, so the PASS
below, with the file untouched, proves this; the series therefore carries no `SUMMARY.md` hunk.
The patch adds no `change`/`convert` (soft count unchanged), no `set_option`, no `erw`, no new
instance, no new import and no own-module warning.

local-cft's `main` has moved since the pin. At revision 2 it was `f6463bf`, the merge of PR #2,
which is this repository's proposal 0002 (its tree equals 0002's `series.patch` applied to
`3a963635f`). PR #2 does not touch `TechDebt.md`, and this series also applies to `f6463bf` with
`git am --3way`. Its entry then still lands directly after the 2026-11-20 entry. The combined
gate run is in *Adoption together with 0002-kummer-unramified-criterion* below.

**Cut-time note (2026-11-22, at the merge with `main` @ `6d6d9f0`).** local-cft's `main` is now
`c652e89`, the merge of PR #3, which is this repository's proposal
`local-cft/0001-adic-completion-local-field`. PR #3 appends its own Part III entry at the same
place, the end of Part III, and adds M29 to Part IV; the operator's cutter regenerated the
dashboard (`dd31bf5`). `lake-manifest.json`, `lakefile.toml` and `lean-toolchain` are unchanged
since `3a963635f`, and none of this series' seven names occurs in `c652e89`'s Lean files. This was
rehearsed in a clone of the mirror. `git am --3way` of `series.patch` on `c652e89` applies the
first commit (Lean and blueprint) cleanly. The second stops on `TechDebt.md` with one conflict
region: PR #3's entry and this one are both inserted before `# Part IV`. Keeping both, PR #3's
first, completes the `git am` with the same diffstat as on the pin, and `dashboard/generate.py`
then regenerates `SUMMARY.md` byte-identical (`git status` clean). That is the cutter's whole
resolution. The entry's *Placement* line names the 2026-11-20 entry and `f6463bf`, the facts at
the pin and at revision 2; the cutter may add "after PR #3's entry". No re-cut is needed: the series
is a series against the pin, it has no Lean conflict with `c652e89`, and a re-cut would only move
ledger text.

The statement-change detector reports 7 header lines. All seven are `+theorem` lines for the new
declarations. No existing declaration's statement changes.

## Verification

`KEEP_SCRATCH=1 bash scripts/upstream_check.sh local-cft upstream/local-cft/0003-local-pow-index`,
run in global-class-field-theory on the two-commit series. The script applies both commits to
`3a963635f` with `git am --3way` and then runs local-cft's own `scripts/local-cft-gate.sh` on the
patched dependency. Below are the gate's results, from the build line on, and the final block.
Lake's `info: … remote URL changed` lines are omitted; they are environment noise from the
scratch's manifest URLs. After the gate, `git status` in the scratch was clean, so the regenerated
`dashboard/SUMMARY.md` is byte-identical to the committed one.

```
Build completed successfully (10453 jobs).
build: green

=== (2) sorry census (<= baseline) ===
sorry census OK: 0 <= baseline 0

=== (2b) dashboard fresh + census agreement ===
scanned 23 file(s)
  sorries        : 0
  strict debt    : 0
  respectT (rm/just): 0/0
wrote dashboard/SUMMARY.md and dashboard/index.html
dashboard: fresh; census agrees (0 sorries)

=== (2c) aggregator completeness (every module reachable from the root) ===
aggregator OK: every content module is reachable from the root import

=== (3) axiom honesty (kernel #print-axioms sweep) ===
AXIOM SWEEP PASS — 956 project decls scanned, 0 use sorryAx

=== (4) blueprint anchoring ===
blueprint anchoring OK: every sorried decl maps to a \lean{} node

=== (5) naming lint (no umbrella namespace) ===
naming lint OK: no umbrella namespace; Mathlib-style naming
local-cft standard-linter notices (own modules): 0 (tracked debt; see TechDebt.md)

LOCAL-CFT GATE PASS

=== (gate) statement-change detector (3a96363..HEAD, *.lean) ===
+theorem one_add_mul_pow_succ {R : Type*} [CommRing R] (n : ℕ) (c y : R) :
+theorem Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker {G : Type*} [Group G] (f : G →* G)
+theorem IsDiscreteValuationRing.natCard_quotient_span_singleton {R : Type*} [CommRing R]
+theorem index_range_powMonoidHom_eq_mul_index_integerUnits (n : ℕ) :
+theorem index_range_powMonoidHom_integerUnits (n : ℕ) (hn : (n : K) ≠ 0) :
+theorem natCard_rootsOfUnity_integer (n : ℕ) (hn : n ≠ 0) :
+theorem index_range_powMonoidHom (n : ℕ) (hn : (n : K) ≠ 0) :
STATEMENT-HEADERS CHANGED: 7

UPSTREAM CHECK localClassFieldTheory upstream/local-cft/0003-local-pow-index: PASS
  gate              : PASS (local-cft-gate.sh: LOCAL-CFT GATE PASS)
  warnings (own)    : 0 (LocalClassFieldTheory/ linter notices; tracked debt, not a failure)
  STATEMENT-HEADERS CHANGED: 7
  patch           : 2 commit(s), 3 file(s), base 3a963635f03a
  scratch         : /tmp/global-cft/scratch/upstream-localClassFieldTheory-2684012-0003-local-pow-index (kept, KEEP_SCRATCH=1; deleted after the probes below)
  logs            : /tmp/global-cft/scratch/upstream-localClassFieldTheory-2684012-0003-local-pow-index.logs
```

Probes in the kept scratch, which was deleted afterwards (the logs directory remains):

* `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for the seven theorems and for
  `exists_forall_exists_pow_eq` and `finiteIndex_range_powMonoidHom`.
* global-class-field-theory's statement was restated verbatim in `namespace LocalField` under
  `open ValuativeRel`, under a probe name, with `index_range_powMonoidHom K n hn` as its body. It
  elaborates, and the two `ConstantInfo.type`s are `==`, also after `consumeMData`; neither has
  universe parameters.
* `python3 scripts/blueprint_uses_walk.py` prints `BLUEPRINT USES WALK PASS` (0 real unreachable
  pairs, 7 aux-cache artifacts, all in nodes this PR does not touch). With `--decl` on the seven
  names, every edge is `same-node` or `direct`. One of them is
  `LocalField.isAdicComplete_maximalIdeal -> def:local-field`, the global instance that the Hensel
  step uses.
* The PDF blueprint (`latexmk -pdf` of `blueprint/src/print.tex` in a `/tmp` copy) builds in two
  passes, 33 pages. The final `print.log` has no undefined control sequence and no undefined
  reference. Its only two "undefined" lines are font-shape substitutions (`OMS/cmtt/m/n`,
  `OMS/cmtt/m/it`), and the unpatched `3a963635f` blueprint has the same two (32 pages).

The summary line's `STATEMENT-HEADERS CHANGED` count is the detector's real count.
`scripts/upstream_gate_lib.sh` once ran the detector in a `$(...)` subshell, so its count never
reached the summary, which always printed 0. This branch fixed that (8134977), and `main` has the
same fix since gcft-201. The first PASS run of this proposal, at filing, used the unfixed library:
it printed `STATEMENT-HEADERS CHANGED: 0` next to a detector listing the seven lines above.

**Revision 2 (2026-11-22).** The review of the merged branch found that the series carried no
local-cft ledger entry. The series now has its second commit, the `TechDebt.md` Part III entry
(*Files touched* above). In the same revision, the first commit takes the reviewer's optional
cast-free form (local-cft `TechDebt.md` Part II, *Cast-free forms for term-mode `▸`*). The `h0`
step of `Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker` was
`fun h => FiniteIndex.index_ne_zero (H := H) (Nat.eq_zero_of_zero_dvd (h ▸ index_dvd_of_le le_sup_left))`.
It is now Mathlib's own idiom (`index_strictAnti`, `GroupTheory/Index.lean`):
`(finiteIndex_of_le (le_sup_left : H ≤ H ⊔ f.ker)).index_ne_zero`. It is still two lines, so the
diffstat is unchanged, and no statement changes. The run above is the run of this revision.

**Re-run at the merge with `main` @ `6d6d9f0` (2026-11-22).** `main` changed
`scripts/upstream_check.sh` and `scripts/upstream_gate_lib.sh` (gcft-175), but only on their `cft`
paths. The check was re-run with the merged tree's scripts, on the same series: `UPSTREAM CHECK
localClassFieldTheory upstream/local-cft/0003-local-pow-index: PASS` (logs
`/tmp/global-cft/scratch/upstream-localClassFieldTheory-802853-0003-local-pow-index.logs`). From
the build line on, its output equals the block above line for line, apart from the scratch and
logs lines.

## Adoption diff for the pin bump (global-class-field-theory)

The PR adds `LocalField.index_range_powMonoidHom` with the same name and statement as the sorried
declaration in global-class-field-theory. **The pin bump must land together with this diff.**
Otherwise the two declarations clash: `environment already contains
'LocalField.index_range_powMonoidHom'`. The adoption has three parts:

1. It deletes the sorried `LocalField.index_range_powMonoidHom` from
   `GlobalClassFieldTheory/SecondInequality/LocalIndices.lean` and updates the module docstring.
   Its one global user, gcft-228's `IsGlobalField.FinitePlace.index_range_powMonoidHom` (the
   finite-place case of `IsGlobalField.Place.index_range_powMonoidHom`, in the same file), then
   resolves to the upstream theorem, whose type is the identical `Expr`; so do future uses.
2. In `blueprint/src/content.tex` it moves `LocalField.index_range_powMonoidHom` to the reused
   (`\leanok`) node `def:local-kummer`, next to `LocalField.finiteIndex_range_powMonoidHom`.
   `thm:local-pow-index` keeps the label, gcft-228's ten helper names and its `\uses`, and is
   reworded as the place-level node of `IsGlobalField.Place.index_range_powMonoidHom`, which
   gcft-228 proved. Its `\leanok` (statement and proof) waits for the gateway: after this adoption
   the place-level theorem reaches `sorryAx` only through
   `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`, which proposal
   `local-cft/0001` (local-cft PR #3, already on local-cft's `main`) removes, so the bump's `\leanok`
   sweep marks the node once both adoptions have landed.
   Without the move, `scripts/blueprint_dag_check.py --lean` reports "NEW NAME ALREADY EXISTS
   UPSTREAM". `\uses{thm:local-pow-index}` of `thm:s-ideles-pow-index` stays correct: that node
   uses the place-level statement.
3. The bump itself is the operator's, as always: `lake-manifest.json` and
   `scripts/.dependency-pins` move together. Then run `python3 scripts/sorry_census.py
   --set-baseline` (the baseline falls by 1: 369 → 368 at filing, 343 → 342 at the first merge
   with `main`, 325 → 324 on `main` @ `fad94cd` at revision 2, 324 → 323 on `main` @ `5708b6d`,
   323 → 322 on `main` @ `f628403`, 319 → 318 on `main` @ `91319f0`, 286 → 285 on `main` @
   `6d6d9f0`, 269 → 268 on `main` @ `892e280`, 257 → 256 on `main` @ `5eec133`, 248 → 247 on
   `main` @ `01db45a` + gcft-228, 247 → 246 on `main` @ `e5f6962` + gcft-228) and `python3
   dashboard/generate.py`, and remove the proposal directory
   `upstream/local-cft/0003-local-pow-index/` (the dashboard counts open proposals).

The diff was verified in a scratch. The scratch was this repository at main `7ecaccb` with the
adoption applied; this gives the same two files, byte for byte, as applying the diff below to the
proposal commit. In the scratch, `.lake/packages/localClassFieldTheory` pointed at local-cft
`3a96363` plus this patch, and `lake-manifest.json` and `scripts/.dependency-pins` were moved to
that rev (the simulated bump). Results:
`lake build` completed successfully with 0 own-module warnings. The sorry notices went from 295 to
294. `scripts/global-cft-gate.sh` printed `GLOBAL-CFT GATE PASS` (census 368, axiom sweep 1017
declarations), and `scripts/blueprint_dag_check.py --lean` printed OK (239 `\leanok` names
resolve, none of the 357 new ones exists). `git apply --check` of the diff succeeds on the proposal
commit.

**Refreshed at the merge with `main` (2026-11-22).** On `main`, proposal 0002's task rewrote the
last line of the `thm:kummer-unramified-criterion` proof. That line is the leading context of this
diff's last hunk, so the diff as first filed no longer applied. The diff below was regenerated on
the merged tree, the same way as the first version: `git diff` of the adopted files, without the
`diff --git`/`index` lines and the hunk function context. The same method reproduces the first
version byte for byte on the proposal commit. The 52 `+`/`-` lines of the two versions are
identical; three hunk headers and that one context line differ. `git apply --check` passes on the
merged tree with no offset. If proposal 0002's adoption is applied first, use the stacked diff of
the next section instead.

**Refreshed again at revision 2 (2026-11-22, merge with `main` @ `fad94cd`).** `main` had added text
above `def:local-kummer` in `blueprint/src/content.tex`, so the diff still applied, but only with
offsets: 116 lines for the first `content.tex` hunk and 133 for the second. Both this diff and the
stacked one below were regenerated on the merged tree by the same method. In each, only the two
`content.tex` hunk headers change. Every `+`/`-` line and every context line is identical.
`git apply --check` passes with no offset: this diff on the merged tree, and the stacked diff on the
merged tree with 0002's adoption diff applied. After 0002's diff, this one still fails, now at
`content.tex:1900`.

**Refreshed again at the merges with `main` @ `5708b6d`, @ `f628403` and @ `91319f0`
(2026-11-22).** On `main`, gcft-128 added 9 lines to the node `thm:ideles-union-s-ideles`; then
gcft-109 added 27 lines to the places nodes of chapter `chap:foundations` and gcft-173 added 5 to
`thm:tate-cohomology-pi`; then gcft-193 added 34 lines to `def:arch-inv`, all above
`def:local-kummer` in `blueprint/src/content.tex`, and gcft-222 added 14 lines to
`thm:kummer-galois-abelian`, between this diff's two `content.tex` hunks. Each time both diffs
applied only with offsets (9 lines; then 32; then 34 and 48), and each time both were regenerated
on the merged tree by the same method. On the previous merged tree (`0ec6134`, `0c5a811`, then
`0c5778a`) the method reproduces the previous versions byte for byte. Again only the two
`content.tex` hunk headers of each diff change; every `+`/`-` line and every context line is
identical. `git apply --check` passes with no offset, for this diff on the merged tree and for the
stacked diff after 0002's adoption diff. After 0002's diff, this one fails at `content.tex:1975`.

**Rebased by one context line, and refreshed, at the merge with `main` @ `6d6d9f0`
(2026-11-22).** Between `91319f0` and `6d6d9f0`, `main` added text above `def:local-kummer` in
`blueprint/src/content.tex`, and gcft-122 added `def:idele-norm` to the `\uses` of
`thm:local-pow-index`. That `\uses` line is a context line of this diff's second `content.tex`
hunk, so the diff no longer applied. Both diffs were rebased: the context line now reads
`\uses{def:local-kummer, def:local-field, def:place, def:global-field, def:idele-norm}`. The
adoption leaves that line as it is, because the reworded node is the place-level statement, and
its normalised absolute value is what the edge records. Both diffs were then regenerated on the
merged tree by the same method, which reproduces the previous versions byte for byte on
`68307a6`. In each diff only the two `content.tex` hunk headers and that one context line change;
every `+`/`-` line is identical. `git apply --check` passes with no offset, for this diff on the
merged tree and for the stacked diff after 0002's adoption diff. After 0002's diff, this one fails
at `content.tex:2342`.

**Refreshed again at the merge with `main` @ `892e280` (2026-11-22).** Between `6d6d9f0` and
`892e280`, `main` added text above `def:local-kummer` in `blueprint/src/content.tex` and between
this diff's two `content.tex` hunks, so both diffs applied only with offsets. Both were regenerated
on the merged tree by the same method, which reproduces the previous versions byte for byte on
`9faa6ed`. Again only the two `content.tex` hunk headers of each diff change: 2342 → 2552 for
both, then 2452 → 2704 (this diff) and 2460 → 2712 (the stacked one). Every `+`/`-` line and every
context line is identical. `git apply --check` passes with no offset, for this diff on the merged
tree and for the stacked diff after 0002's adoption diff. After 0002's diff, this one fails at
`LocalIndices.lean:24` and `content.tex:2552`.

**Refreshed again at the merge with `main` @ `5eec133` (2026-11-23).** Between `892e280` and
`5eec133`, `main` (gcft-120, gcft-144, gcft-121 and gcft-146) grew `blueprint/src/content.tex` by
a net 135 lines (159 added, 24 removed), all in the nodes of chapters `chap:foundations` and
`chap:galois`, above `def:local-kummer`. So both diffs applied only with that offset, and nothing
moved between their two `content.tex` hunks. Both were regenerated on the merged
tree by the same method, which reproduces the previous versions byte for byte on `3ce32ad`. Again
only the two `content.tex` hunk headers of each diff change: 2552 → 2687 for both, then 2704 →
2839 (this diff) and 2712 → 2847 (the stacked one). Every `+`/`-` line and every context line is
identical. `git apply --check` passes with no offset, for this diff on the merged tree and for the
stacked diff after 0002's adoption diff. After 0002's diff, this one fails at
`LocalIndices.lean:24` and `content.tex:2687`.

**Regenerated by gcft-228 (2026-11-23, on `main` @ `01db45a` + gcft-228).** Between `5eec133` and
`aeb0081`, gcft-161 added 24 lines above `def:local-kummer`, so both diffs applied with that offset
only. Then gcft-228 proved `IsGlobalField.Place.index_range_powMonoidHom` and edited the very lines
both diffs touch, so they were regenerated by the same method: the plain diff on the gcft-228 tree,
the stacked one on that tree with 0002's adoption diff applied. What changed, besides the hunk
headers. (a) In `content.tex`, `thm:local-pow-index` lists ten more `\lean{}` names (gcft-228's
helpers, which stay in the node), its statement `\uses` gained `thm:global-valuation-subring-dvr`,
`thm:finite-place-local-field` (the gcft-02 hygiene item), `def:finite-place-intrinsic` and
`def:infinite-place`, and its proof a `\uses{thm:adic-residue-finite}` and the place-level argument.
The adoption keeps all of these. It replaces only the title, the local-field sentences of the
statement and the Herbrand-quotient sketch of the local proof, which is now local-cft's
`thm:pow-subgroup-index`; the `+` text is the node's place-level statement and proof as gcft-228
wrote them. (b) In `LocalIndices.lean`, the deletion hunk's trailing context is now
`LocalField.addVal_eq_neg_log` (moved there by gcft-228 from `IdealTheoretic/CongruenceSubgroup.lean`)
instead of `end LocalField`, and gcft-228's new implementation-notes paragraph shifts the later
hunk. The `def:local-kummer` and module-docstring edits are unchanged. `git apply --check` passes
with no offset, the plain diff on the gcft-228 tree and the stacked diff on it after 0002's adoption
diff (which itself still applies, with offsets: 14 lines in `LocalIndices.lean`, 1167 and 1247 in
`content.tex`). After 0002's diff the plain one fails at `LocalIndices.lean:24` and
`content.tex:2846`. The diffs were first regenerated on `main` @ `01db45a` + gcft-228 and again at
the gcft-228 worker's merge with `main` @ `e5f6962`, where gcft-124 had added 74 lines above
`def:local-kummer`; there only the three `content.tex` hunk headers of each diff moved (2772 → 2846,
2924 → 2998, 2935 → 3009 for the plain one, 2772 → 2846, 2932 → 3006, 2943 → 3017 for the stacked
one), every `+`/`-` and context line staying the same. The compile test and the blueprint checks were redone (next section). The PDF
blueprint builds with 162 overfull boxes both un-adopted (`main`'s count) and after the plain diff;
after 0002's diff and the stacked one it has 163, the extra one in 0002's text of
`thm:kummer-unramified-criterion` (a long `\texttt` name); no undefined reference in any of the three.

```diff
--- a/GlobalClassFieldTheory/SecondInequality/LocalIndices.lean
+++ b/GlobalClassFieldTheory/SecondInequality/LocalIndices.lean
@@ -24,13 +24,15 @@
 ## Main statements
 
 * `LocalField.isUnramified_kummer_iff`, `LocalField.finrank_kummer_eq_one_iff`.
-* `LocalField.index_range_powMonoidHom`, `IsGlobalField.Place.index_range_powMonoidHom`.
+* `IsGlobalField.Place.index_range_powMonoidHom`.
 
 ## Implementation notes
 
 This file formalises the nodes `thm:kummer-unramified-criterion` and `thm:local-pow-index` of
-blueprint chapter `chap:second-inequality`. Both are dependency-change candidates for local-cft
-(which proves the finiteness of `[K_vˣ : K_vˣⁿ]`, `LocalField.finiteIndex_range_powMonoidHom`).
+blueprint chapter `chap:second-inequality`. The index of `n`-th powers of a nonarchimedean local
+field is local-cft's `LocalField.index_range_powMonoidHom` (node `def:local-kummer`), next to its
+finiteness `LocalField.finiteIndex_range_powMonoidHom`; `thm:local-pow-index` is its place-level
+form. `thm:kummer-unramified-criterion` is a dependency-change candidate for local-cft.
 The Kummer extension `K_v(a^{1/n})` is `Field.kummerExtension` of `⟨a⟩ K_vˣⁿ` inside `K_vˢᵉᵖ`, with
 local-cft's extended valuative relation `LocalField.valuativeRelOfFinite`. The normalised
 absolute value `|n|_v = q^{-v(n)}` is written through the residue field cardinality and
@@ -102,18 +104,6 @@
       a ∈ (powMonoidHom n : Kˣ →* Kˣ).range :=
   sorry
 
-/-- **Index of `n`-th powers**: for `n` invertible in `K_v`,
-`[K_vˣ : K_vˣⁿ] = n · #μ_n(K_v) / |n|_v = n · #μ_n(K_v) · q^{v(n)}`. (Not in NSW; standard.
-Proved in local-cft by the dependency-change proposal `upstream/local-cft/0003-local-pow-index`,
-with this exact statement; this sorried copy is deleted at the pin bump.) -/
--- blueprint: thm:local-pow-index
-theorem index_range_powMonoidHom (n : ℕ) (hn : (n : K) ≠ 0) :
-    (powMonoidHom n : Kˣ →* Kˣ).range.index =
-      n * Nat.card (rootsOfUnity n K) *
-        Nat.card (IsLocalRing.ResidueField (valuation K).integer) ^
-          (addVal K (Additive.ofMul (Units.mk0 (n : K) hn))).toNat :=
-  sorry
-
 open scoped WithZero in
 /-- The normalised valuation of a nonarchimedean local field `F` is `-log v` for any compatible
 surjective `v : Valuation F ℤᵐ⁰` (for `K_P`: Mathlib's `Valued.v`). Both are additive; by
--- a/blueprint/src/content.tex
+++ b/blueprint/src/content.tex
@@ -2846,10 +2846,13 @@
 \begin{definition}[Local Kummer and Artin--Schreier tools (local-cft)]
 \label{def:local-kummer}
 \lean{LocalField.exists_forall_exists_pow_eq, LocalField.finiteIndex_range_powMonoidHom,
-  LocalField.artinSchreierSymbol, LocalField.artinSchreierRange}
+  LocalField.index_range_powMonoidHom, LocalField.artinSchreierSymbol,
+  LocalField.artinSchreierRange}
 \leanok
-Units close to $1$ are $n$-th powers ($n$ invertible), $K^{\times n}$ has finite index, and the
-Artin--Schreier symbol and range of a local field of characteristic $p$. (local-cft.)
+Units close to $1$ are $n$-th powers ($n$ invertible), $K^{\times n}$ has finite index, in fact
+$[K^\times:K^{\times n}]=n\cdot\#\mu_n(K)\cdot q^{v_K(n)}=n\cdot\#\mu_n(K)/\lvert n\rvert_K$
+(\texttt{LocalField.index\_range\_powMonoidHom}), and the Artin--Schreier symbol and range of a
+local field of characteristic $p$. (local-cft.)
 \end{definition}
 
 \begin{definition}[Kummer extensions and the Kummer pairing]
@@ -2998,9 +3001,9 @@
 $a\in K_v^{\times n}$: if $a=b^n$, then $\alpha/b\in\mu_n\subseteq K_v$.
 \end{proof}
 
-\begin{theorem}[Index of $n$-th powers in local fields]
+\begin{theorem}[Index of $n$-th powers at the places of a global field]
 \label{thm:local-pow-index}
-\lean{LocalField.index_range_powMonoidHom, IsGlobalField.Place.index_range_powMonoidHom,
+\lean{IsGlobalField.Place.index_range_powMonoidHom,
   LocalField.addVal_eq_neg_log, IsGlobalField.FinitePlace.natCard_residueField_completion,
   IsGlobalField.FinitePlace.index_range_powMonoidHom, MulEquiv.index_range_powMonoidHom,
   Real.rootsOfUnity_le_rootsOfUnity_two, Real.natCard_rootsOfUnity, Real.index_range_powMonoidHom,
@@ -3009,25 +3012,18 @@
 \uses{def:local-kummer, def:local-field, def:place, def:global-field, def:idele-norm,
   thm:global-valuation-subring-dvr, thm:finite-place-local-field, def:finite-place-intrinsic,
   def:infinite-place}
-For a nonarchimedean local field $K_v$ and $n$ invertible in $K_v$,
-$[K_v^\times:K_v^{\times n}]=n\cdot\#\mu_n(K_v)/\lvert n\rvert_v$; at an infinite place,
-$[\R^\times:\R^{\times n}]=\gcd(n,2)$ and $[\C^\times:\C^{\times n}]=1$. So at every place $v$ of a
-global field $K$, for $n$ invertible in $K$,
-$[K_v^\times:K_v^{\times n}]=n\cdot\#\mu_n(K_v)/\lvert n\rvert_v$ with the normalised absolute value.
-(Not in NSW as stated; standard.
-Dependency change for local-cft, which already proves finiteness: the nonarchimedean statement is
-proved upstream by the proposal \texttt{upstream/local-cft/0003-local-pow-index}, local-cft node
-\texttt{thm:pow-subgroup-index}. For nonarchimedean $K_v$ it is also Tate's local Euler--Poincar\'e
-formula NSW (7.3.1) for $\mu_n$, with $H^1(K_v,\mu_n)\cong K_v^\times/K_v^{\times n}$ and
+For a place $v$ of a global field $K$ and $n$ invertible in $K$,
+$[K_v^\times:K_v^{\times n}]=n\cdot\#\mu_n(K_v)/\lvert n\rvert_v$ with the normalised absolute value;
+at an infinite place, $[\R^\times:\R^{\times n}]=\gcd(n,2)$ and $[\C^\times:\C^{\times n}]=1$.
+(Not in NSW as stated; standard. For finite $v$ it is also Tate's local Euler--Poincar\'e formula
+NSW (7.3.1) for $\mu_n$, with $H^1(K_v,\mu_n)\cong K_v^\times/K_v^{\times n}$ and
 $\#H^2(K_v,\mu_n)=n$ (7.1.8)(ii); the proofs here and in local-cft need no cohomology.)
 \end{theorem}
 \begin{proof}
 \uses{thm:adic-residue-finite}
-Herbrand-quotient argument for the trivial action: $q_{0,n}(K_v^\times)=q_{0,n}(\Z)q_{0,n}(\OO_v^\times)$
-and $q_{0,n}(\OO_v^\times)=q_{0,n}(U^{(m)})$ for small open $U^{(m)}\cong\OO_v$ (logarithm), with
-$q_{0,n}(\OO_v)=1/\lvert n\rvert_v$ (NSW (1.7.5)--(1.7.6) for $q_{0,n}$).
-At the places of a global field: at a finite place $v$ this is the local statement for the local
-field $K_v$, which reads $n\cdot\#\mu_n(K_v)\cdot q^{v(n)}$ with $q=\#\kappa(\OO_{K_v})=\#\kappa(v)$ (the
+At a finite place $v$ this is local-cft's index formula for the nonarchimedean local field $K_v$
+(Definition~\ref{def:local-kummer}), which reads
+$n\cdot\#\mu_n(K_v)\cdot q^{v(n)}$ with $q=\#\kappa(\OO_{K_v})=\#\kappa(v)$ (the
 valuation ring of local-cft's valuative relation on $K_v$ is Mathlib's $\OO_v$, whose residue field
 is $v/\mathfrak m_v$, Theorem~\ref{thm:adic-residue-finite}); and $\lvert n\rvert_v=q^{-v(n)}$, as
 local-cft's normalised valuation is $-\log$ of every compatible valuation $w$ of a local field onto
```

## Adoption together with 0002-kummer-unramified-criterion

global-class-field-theory's proposal `upstream/local-cft/0002-kummer-unramified-criterion/` is
filed against the same local-cft rev `3a963635f`, so one pin bump may adopt both proposals. Their
adoption diffs edit the same lines: the `\lean{}` list and prose of `def:local-kummer` in
`blueprint/src/content.tex`, and the module docstring of
`GlobalClassFieldTheory/SecondInequality/LocalIndices.lean`. Also, 0002's adoption proves
`LocalField.finrank_kummer_eq_one_iff`, whose `sorry` is the leading context of the deletion hunk
above. So neither diff applies after the other, in either order. Each applies alone.

If 0002's adoption diff is applied first (at an earlier bump, or first at the same bump), apply
this stacked diff instead of the one above. It makes the same edits on 0002's text. It drops the
plain diff's "`thm:kummer-unramified-criterion` is a dependency-change candidate for local-cft",
because 0002's adoption makes that sentence untrue. If this proposal is adopted first and 0002
later, 0002's diff fails at the same places and needs the same rebase.

The stacked diff was verified in scratches:

* Upstream, the two series compose. 0002's `series.patch` and this one, concatenated in that order,
  pass `scripts/upstream_check.sh local-cft` (`KEEP_SCRATCH=1`). This was re-run at revision 2 on
  the two-commit series. `git am --3way` applies the three commits (6 files). Then local-cft's own
  gate on the result prints `LOCAL-CFT GATE PASS`: build green (10457 jobs), census 0 ≤ 0,
  dashboard fresh (24 files; `git status` clean after the gate), aggregator OK, `AXIOM SWEEP PASS
  — 963 project decls scanned, 0 use sorryAx`, anchoring and naming OK, 0 own-module notices. The
  detector lists 12 header lines (this proposal's 7 and 0002's 5), all `+theorem`, with no `-`
  line. Both patches touch local-cft's `blueprint/src/content.tex`, in different places. 0002 has
  since landed upstream as local-cft PR #2. The scratch's tree after 0002's commit is
  `449b8b4`, the tree of local-cft's `main` `f6463bf`, so this run is also the check of this
  series on local-cft's current `main`.
* `git apply --check` of the stacked diff passes, with no offset, on the merged tree with 0002's
  diff applied. A `git merge-file --diff3` of the two single adoptions over the merged tree has 2
  conflict regions per file. Outside them, the stacked result contains all of that union's text,
  in order. All of this was re-checked at revision 2 on the merged tree with `main` @ `fad94cd`,
  and again on the merged trees with `main` @ `5708b6d`, @ `f628403`, @ `91319f0`, @ `6d6d9f0`,
  @ `892e280` and @ `5eec133`.
* `LocalIndices.lean` was compiled with `lean` and the lakefile's `leanOptions`, against a
  local-cft build of `3a963635f` + 0002's series + this series. `LEAN_PATH` was this repository's
  `lake env printenv LEAN_PATH`, with local-cft's build directory replaced by that build's. At
  revision 2 this was redone on the merged tree with `main` @ `fad94cd`, against the revision's
  series. That local-cft build was a dev scratch at the same commits: its tree after 0002 is
  `f6463bf`'s, and it built with 10457 jobs and no own-module warning. The results below are that
  run's, and the first run's were the same. After both adoptions (0002's diff, then this one) the
  file compiles with 0 errors and one `declaration uses sorry` notice, for gcft-228's
  `IsGlobalField.Place.index_range_powMonoidHom`. `#print axioms` gives `[propext,
  Classical.choice, Quot.sound]` for `LocalField.isUnramified_kummer_iff`,
  `LocalField.finrank_kummer_eq_one_iff`, their helpers
  `Field.kummerExtension_closure_singleton_sup_eq_adjoin` and
  `Valuation.valuationSubring_unitGroup_eq_range`, and `LocalField.index_range_powMonoidHom`. The
  last one now resolves to the module `LocalClassFieldTheory.Existence.Kummer`. Against the same
  scratch, the un-adopted file and the file with only 0002's diff applied both fail with
  "`LocalField.index_range_powMonoidHom` has already been declared". With only the plain diff
  above applied, the file compiles with three `sorry` notices: 0002's two declarations, not yet
  adopted, and gcft-228's. The merge with `main` @ `5708b6d` changed no Lean file in the import
  closure of `LocalIndices.lean` (the file itself and six own modules), so the test was not
  repeated there. The merges with `main` @ `f628403` and @ `91319f0` changed
  `Foundations/Place.lean` (gcft-109) and `SecondInequality/KummerTheory.lean` (gcft-222), both in
  that closure, so the test was redone on each of those merged trees after its `lake build`. It
  ran against the same dev scratch, which is still up to date (`lake build --no-build`: all 10457
  jobs current). Its two series commits have the same `git patch-id` as this `series.patch`, and
  its tree after 0002 is still `f6463bf`'s. Both times all the results above were reproduced
  exactly. The merge with `main` @ `6d6d9f0` changed `Foundations/AdeleRing.lean`,
  `Foundations/IdeleNorm.lean`, `Foundations/LocalFieldAtPlace.lean` and
  `SecondInequality/KummerTheory.lean`, all in that closure, so the test was redone once more on
  the merged tree after its `lake build`, against the same dev scratch (still up to date, patch-ids
  identical). All the results above were again reproduced exactly. The merge with `main` @
  `892e280` changed `Foundations/AdeleRing.lean`, `Foundations/IdeleNorm.lean` and
  `SecondInequality/KummerTheory.lean`, all in that closure. Since gcft-122 the closure also contains
  `Foundations/SIdeles.lean`, so it is seven own modules, not six. The test was redone on the
  merged tree after its `lake build` (10978 jobs), against the same dev scratch (still up to date:
  all 10457 jobs current; patch-ids identical). All four outputs were identical to the previous
  run's, line numbers included. The merge with `main` @ `5eec133` changed
  `Foundations/AdeleRing.lean` (gcft-120, gcft-121), which now imports the two new modules
  `Foundations/FunctionFieldGenus.lean` and `Foundations/StrongApproximation.lean` (gcft-120). So
  the closure is now the file and nine own modules: `Foundations.{GlobalField, Place,
  LocalFieldAtPlace, FunctionFieldGenus, StrongApproximation, AdeleRing, SIdeles, IdeleNorm}` and
  `SecondInequality.KummerTheory`. The test was redone on the merged tree after its `lake build`
  (10984 jobs), against the same dev scratch (still up to date: all 10457 jobs current; patch-ids
  identical; tree after 0002 still `449b8b4`). All four outputs were identical to the previous
  run's, line numbers included.
  At gcft-228 (2026-11-23) the test was redone on the gcft-228 tree (`main` @ `01db45a` +
  gcft-228) after its `lake build` (10984 jobs), against the same dev scratch (all 10457 jobs
  current; patch-ids identical). gcft-228 added no import, so the closure is unchanged. The
  un-adopted file and the file with only 0002's diff still fail with "has already been declared".
  With only the plain diff the file compiles with two `sorry` notices, 0002's two declarations;
  after both adoptions it compiles with 0 errors and no notice, gcft-228's theorem being proved.
  `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for local-cft's
  `LocalField.index_range_powMonoidHom`, for `isUnramified_kummer_iff`,
  `finrank_kummer_eq_one_iff`, `LocalField.addVal_eq_neg_log` and
  `NumberField.InfinitePlace.Completion.index_range_powMonoidHom`, and `[propext, sorryAx,
  Classical.choice, Quot.sound]` for `IsGlobalField.Place.index_range_powMonoidHom` and
  `IsGlobalField.FinitePlace.index_range_powMonoidHom`. Their `sorryAx` is the gateway's, which is
  not in that scratch (proposal 0001): on the un-adopted tree the kernel trace of both finds
  exactly two sorried declarations, the gateway and this proposal's `LocalField.index_range_powMonoidHom`.
  The gcft-228 worker's merge with `main` @ `e5f6962` changed `Foundations/IdeleNorm.lean`, in the
  closure (gcft-124 dropped a redundant public import), so the test was redone on that merged tree
  after its `lake build` (10984 jobs): all four outputs and the `#print axioms` lines were identical.
* `scripts/blueprint_dag_check.py` and `scripts/blueprint_anchor.py` pass on the blueprint after
  both adoptions: 223 nodes and 89 `\leanok` on the merged tree with `main` @ `5eec133` (85 with
  `main` @ `892e280`, 222 nodes and 76 with `main` @ `6d6d9f0`, 64 with `main` @ `91319f0`, 62 with `main` @ `f628403`, 61 with `main` @ `5708b6d`, 60 at revision 2,
  and 220 nodes with 50 `\leanok` at the first merge). They also pass with the plain diff alone
  (88 `\leanok`; 84 at `892e280`, 75 at `6d6d9f0`) and on the un-adopted merged tree (88; 84 at
  `892e280`, 75 at `6d6d9f0`). On the gcft-228 tree: 223 nodes and 89 `\leanok` un-adopted, 89 with the plain
  diff, 90 after both adoptions (90, 90 and 91 after the merge with `main` @ `e5f6962`, which
  brought gcft-124's `\leanok`); `blueprint_anchor.py` OK on each.

The stacked diff is fenced as `udiff`, so that extracting "the ```` ```diff ```` block" of this
README still gives the plain diff above.

```udiff
--- a/GlobalClassFieldTheory/SecondInequality/LocalIndices.lean
+++ b/GlobalClassFieldTheory/SecondInequality/LocalIndices.lean
@@ -27,7 +27,7 @@
 * `LocalField.isUnramified_kummer_iff`, `LocalField.finrank_kummer_eq_one_iff`, with the helpers
   `Field.kummerExtension_closure_singleton_sup_eq_adjoin` (`K((⟨a⟩ Kˣⁿ)^{1/n}) = K(α)` for
   `αⁿ = a`) and `Valuation.valuationSubring_unitGroup_eq_range`.
-* `LocalField.index_range_powMonoidHom`, `IsGlobalField.Place.index_range_powMonoidHom`.
+* `IsGlobalField.Place.index_range_powMonoidHom`.
 
 ## Implementation notes
 
@@ -36,8 +36,9 @@
 `LocalField.isUnramified_iff_of_pow_eq_of_adjoin_eq_top` and
 `IntermediateField.adjoin_simple_eq_bot_iff_mem_range_powMonoidHom` (landed from the dependency
 change `upstream/local-cft/0002-kummer-unramified-criterion`), transported along
-`K_v(a^{1/n}) = K_v(α)`. The index of `n`-th powers is a dependency-change candidate for local-cft
-(which proves the finiteness of `[K_vˣ : K_vˣⁿ]`, `LocalField.finiteIndex_range_powMonoidHom`).
+`K_v(a^{1/n}) = K_v(α)`. The index of `n`-th powers of a nonarchimedean local field is local-cft's
+`LocalField.index_range_powMonoidHom` (node `def:local-kummer`), next to its finiteness
+`LocalField.finiteIndex_range_powMonoidHom`; `thm:local-pow-index` is its place-level form.
 The Kummer extension `K_v(a^{1/n})` is `Field.kummerExtension` of `⟨a⟩ K_vˣⁿ` inside `K_vˢᵉᵖ`, with
 local-cft's extended valuative relation `LocalField.valuativeRelOfFinite`. The normalised
 absolute value `|n|_v = q^{-v(n)}` is written through the residue field cardinality and
@@ -180,18 +181,6 @@
   rw [Field.kummerExtension_closure_singleton_sup_eq_adjoin K _ n a hα₀,
     IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff_mem_range_powMonoidHom n hα₀]
 
-/-- **Index of `n`-th powers**: for `n` invertible in `K_v`,
-`[K_vˣ : K_vˣⁿ] = n · #μ_n(K_v) / |n|_v = n · #μ_n(K_v) · q^{v(n)}`. (Not in NSW; standard.
-Proved in local-cft by the dependency-change proposal `upstream/local-cft/0003-local-pow-index`,
-with this exact statement; this sorried copy is deleted at the pin bump.) -/
--- blueprint: thm:local-pow-index
-theorem index_range_powMonoidHom (n : ℕ) (hn : (n : K) ≠ 0) :
-    (powMonoidHom n : Kˣ →* Kˣ).range.index =
-      n * Nat.card (rootsOfUnity n K) *
-        Nat.card (IsLocalRing.ResidueField (valuation K).integer) ^
-          (addVal K (Additive.ofMul (Units.mk0 (n : K) hn))).toNat :=
-  sorry
-
 open scoped WithZero in
 /-- The normalised valuation of a nonarchimedean local field `F` is `-log v` for any compatible
 surjective `v : Valuation F ℤᵐ⁰` (for `K_P`: Mathlib's `Valued.v`). Both are additive; by
--- a/blueprint/src/content.tex
+++ b/blueprint/src/content.tex
@@ -2846,12 +2846,15 @@
 \begin{definition}[Local Kummer and Artin--Schreier tools (local-cft)]
 \label{def:local-kummer}
 \lean{LocalField.exists_forall_exists_pow_eq, LocalField.finiteIndex_range_powMonoidHom,
-  LocalField.artinSchreierSymbol, LocalField.artinSchreierRange,
+  LocalField.index_range_powMonoidHom, LocalField.artinSchreierSymbol,
+  LocalField.artinSchreierRange,
   LocalField.isUnramified_iff_of_pow_eq_of_adjoin_eq_top,
   IntermediateField.adjoin_simple_eq_bot_iff_mem_range_powMonoidHom}
 \leanok
-Units close to $1$ are $n$-th powers ($n$ invertible), $K^{\times n}$ has finite index, and the
-Artin--Schreier symbol and range of a local field of characteristic $p$; the unramified Kummer
+Units close to $1$ are $n$-th powers ($n$ invertible), $K^{\times n}$ has finite index, in fact
+$[K^\times:K^{\times n}]=n\cdot\#\mu_n(K)\cdot q^{v_K(n)}=n\cdot\#\mu_n(K)/\lvert n\rvert_K$
+(\texttt{LocalField.index\_range\_powMonoidHom}), and the Artin--Schreier symbol and range of a
+local field of characteristic $p$; the unramified Kummer
 criterion: for $n$ invertible in the residue field, $\mu_n\subseteq K$ and $L=K(\alpha)$ with
 $\alpha^n=a$, $L/K$ is unramified iff $a\in\OO_K^\times K^{\times n}$, and $K(\alpha)=K$ iff
 $a\in K^{\times n}$. (local-cft.)
@@ -3006,9 +3009,9 @@
 $a\in K_v^{\times n}$: if $a=b^n$, then $\alpha/b\in\mu_n\subseteq K_v$.
 \end{proof}
 
-\begin{theorem}[Index of $n$-th powers in local fields]
+\begin{theorem}[Index of $n$-th powers at the places of a global field]
 \label{thm:local-pow-index}
-\lean{LocalField.index_range_powMonoidHom, IsGlobalField.Place.index_range_powMonoidHom,
+\lean{IsGlobalField.Place.index_range_powMonoidHom,
   LocalField.addVal_eq_neg_log, IsGlobalField.FinitePlace.natCard_residueField_completion,
   IsGlobalField.FinitePlace.index_range_powMonoidHom, MulEquiv.index_range_powMonoidHom,
   Real.rootsOfUnity_le_rootsOfUnity_two, Real.natCard_rootsOfUnity, Real.index_range_powMonoidHom,
@@ -3017,25 +3020,18 @@
 \uses{def:local-kummer, def:local-field, def:place, def:global-field, def:idele-norm,
   thm:global-valuation-subring-dvr, thm:finite-place-local-field, def:finite-place-intrinsic,
   def:infinite-place}
-For a nonarchimedean local field $K_v$ and $n$ invertible in $K_v$,
-$[K_v^\times:K_v^{\times n}]=n\cdot\#\mu_n(K_v)/\lvert n\rvert_v$; at an infinite place,
-$[\R^\times:\R^{\times n}]=\gcd(n,2)$ and $[\C^\times:\C^{\times n}]=1$. So at every place $v$ of a
-global field $K$, for $n$ invertible in $K$,
-$[K_v^\times:K_v^{\times n}]=n\cdot\#\mu_n(K_v)/\lvert n\rvert_v$ with the normalised absolute value.
-(Not in NSW as stated; standard.
-Dependency change for local-cft, which already proves finiteness: the nonarchimedean statement is
-proved upstream by the proposal \texttt{upstream/local-cft/0003-local-pow-index}, local-cft node
-\texttt{thm:pow-subgroup-index}. For nonarchimedean $K_v$ it is also Tate's local Euler--Poincar\'e
-formula NSW (7.3.1) for $\mu_n$, with $H^1(K_v,\mu_n)\cong K_v^\times/K_v^{\times n}$ and
+For a place $v$ of a global field $K$ and $n$ invertible in $K$,
+$[K_v^\times:K_v^{\times n}]=n\cdot\#\mu_n(K_v)/\lvert n\rvert_v$ with the normalised absolute value;
+at an infinite place, $[\R^\times:\R^{\times n}]=\gcd(n,2)$ and $[\C^\times:\C^{\times n}]=1$.
+(Not in NSW as stated; standard. For finite $v$ it is also Tate's local Euler--Poincar\'e formula
+NSW (7.3.1) for $\mu_n$, with $H^1(K_v,\mu_n)\cong K_v^\times/K_v^{\times n}$ and
 $\#H^2(K_v,\mu_n)=n$ (7.1.8)(ii); the proofs here and in local-cft need no cohomology.)
 \end{theorem}
 \begin{proof}
 \uses{thm:adic-residue-finite}
-Herbrand-quotient argument for the trivial action: $q_{0,n}(K_v^\times)=q_{0,n}(\Z)q_{0,n}(\OO_v^\times)$
-and $q_{0,n}(\OO_v^\times)=q_{0,n}(U^{(m)})$ for small open $U^{(m)}\cong\OO_v$ (logarithm), with
-$q_{0,n}(\OO_v)=1/\lvert n\rvert_v$ (NSW (1.7.5)--(1.7.6) for $q_{0,n}$).
-At the places of a global field: at a finite place $v$ this is the local statement for the local
-field $K_v$, which reads $n\cdot\#\mu_n(K_v)\cdot q^{v(n)}$ with $q=\#\kappa(\OO_{K_v})=\#\kappa(v)$ (the
+At a finite place $v$ this is local-cft's index formula for the nonarchimedean local field $K_v$
+(Definition~\ref{def:local-kummer}), which reads
+$n\cdot\#\mu_n(K_v)\cdot q^{v(n)}$ with $q=\#\kappa(\OO_{K_v})=\#\kappa(v)$ (the
 valuation ring of local-cft's valuative relation on $K_v$ is Mathlib's $\OO_v$, whose residue field
 is $v/\mathfrak m_v$, Theorem~\ref{thm:adic-residue-finite}); and $\lvert n\rvert_v=q^{-v(n)}$, as
 local-cft's normalised valuation is $-\log$ of every compatible valuation $w$ of a local field onto
```
