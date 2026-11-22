# Blueprint — Global Class Field Theory

The mathematical spine lives here as a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
dependency graph: each definition/theorem is a node tagged `\lean{<decl>}` (the Lean declaration it
corresponds to) and `\uses{<labels>}` (its blueprint dependencies). The Lean scaffold under
`GlobalClassFieldTheory/` mirrors the graph one-to-one; the **gate requires every sorried decl to be
named by a `\lean{}` node** (`scripts/blueprint_anchor.py`) — no orphan scaffolding.

The specification the blueprint realises is `docs/spine-brief.md` (the operator's design input): twelve
chapters following Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields* 2nd ed., Chapter VIII (with
(9.1.2)–(9.1.3) for the analytic tail; NSW's Chapter VII is the local theory), for global fields — number
fields and function fields.

## Layout

- `src/content.tex` — the node graph (220 nodes incl. the conventions remark, plus 13 chapter labels), in twelve chapters matching the brief:
  0 Foundations (global fields, intrinsic places, completions as local fields, adèles/idèles, `C_K`,
  S-idèles, S-units) · 1 Galois structure (places over places, decomposition groups ≃ local Galois groups,
  ramification, Frobenius) · 2 Cohomology of the idèle group (`Ĥ^q(G,J_L) = ⊕_v Ĥ^q(G_w, L_wˣ)`, NSW (8.1.2))
  · 3 Archimedean local theory (ℝ, ℂ) · 4 First inequality (Herbrand quotients) · 5 Second inequality
  (algebraic: Kummer theory, Chevalley, Artin–Schreier) · 6 `H¹(C_L)=0`, `#H²(C_L) ∣ [L:K]` · 7 Invariant map,
  reciprocity law and Brauer–Hasse–Noether · 8 The global `FormationModule` · 9 Artin reciprocity, norm
  groups, existence theorem · 10 Ideal-theoretic forms (ray class groups, conductors, Kronecker–Weber, Hilbert
  class field, function-field constant extensions) · 11 Analytic (Hecke L-series, Čebotarev) — last,
  research-level nodes marked `\notready`, nothing in 8–10 depends on it.
  The opening remark `rem:lean-conventions` fixes the Lean-facing conventions every node obeys: `K : Type`;
  `IsGlobalField` an intrinsic `Prop` class (NF instance; the FF direction is a theorem, since `Fq` cannot be
  synthesised); `G_K = Gal(SeparableClosure K / K)`; **intrinsic places** `IsGlobalField.Place K :=
  IsGlobalField.FinitePlace K ⊕ NumberField.InfinitePlace K`, finite places being the discrete valuation
  subrings of `K`, with completions Mathlib's `adicCompletion` over the place's own DVR; ONE restricted product
  `IsGlobalField.AdeleRing K` over all places for number fields and function fields alike, compared with
  Mathlib's `NumberField.AdeleRing (𝓞 K) K` by an isomorphism; `C_L` as `Rep ℤ Gal(L/K)`; the profinite module
  as a direct limit; CFT_clean's profinite layer stack; local-cft's `LocalField.*` API at completions; the
  Serre/NSW normalisation of `inv`; plus the resolutions of the brief's §6 ambiguities and the corrections
  found while checking the brief against NSW and the pinned build (places over ∞ of a function field; the
  global invariant map for non-cyclic layers; NSW Ch. VII is local, not L-series).
- `src/web.tex`, `src/print.tex` — the HTML (plasTeX) and PDF entry points.
- `src/macros/common.tex` (shared), `src/macros/web.tex`, `src/macros/print.tex` (dummy `\lean`,
  `\uses`, … for the PDF build; `\uses` arguments are `\ref`-checked there, so a dangling edge shows
  up as an undefined reference).
- `src/plastex.cfg`, `src/extra_styles.css`, `src/latexmkrc` — leanblueprint / plasTeX / latexmk
  configuration.

## Building

```bash
pip install leanblueprint          # or: uvx --from leanblueprint ...
leanblueprint web                  # HTML + dependency graph -> blueprint/web/
leanblueprint pdf                  # PDF -> blueprint/print/
# without the leanblueprint driver:
(cd blueprint/src && plastex -c plastex.cfg web.tex)
(cd blueprint/src && latexmk -pdf print.tex)
```

Static DAG check (labels unique, every `\uses` resolves, acyclic, no `\lean` name listed twice, no
umbrella namespace, the analytic chapter isolated, critical-path depth, `\leanok` nodes and names split
into reused upstream / proved in-repo); with `--lean` also, against the build, in one kernel walk: every
`\leanok` name either exists upstream or is defined in a `GlobalClassFieldTheory` module and axiom-clean
(no `sorryAx`), no `\leanok` node mixes the two, and no NEW name exists upstream:

```bash
python3 scripts/blueprint_dag_check.py            # static, no build needed
python3 scripts/blueprint_dag_check.py --lean     # needs a current build (`lake build`)
```

The PDF build uses `pdflatex`; `print.tex` declares the few Unicode characters of Lean notation used inside
`\texttt` in `content.tex`.

Build outputs (`web/`, `print/`, `lean_decls`, aux files) are git-ignored. `leanblueprint checkdecls`
needs the `checkdecls` Lean package, which is not a dependency of this repo (the lakefile is
frozen); the gate's `scripts/blueprint_anchor.py` is the authoritative `\lean{}` ↔ Lean check.

## Node convention (matches CFT_clean and local-class-field-theory)

```latex
\begin{theorem}[Completions are local fields]
\label{thm:adic-is-local-field}
\lean{IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion}
\uses{thm:adic-locally-compact, thm:adic-residue-finite, thm:local-field-of-compactSpace}
For a Dedekind domain $R$ with finite residue fields and $v$ a height-one prime, the completion $K_v$ is
a nonarchimedean local field (NSW, VIII \S1, standing hypothesis). \emph{Proof sketch.} ...
\end{theorem}
```

- `\label{}` — stable label, prefixed `def:` / `thm:` / `rem:` / `chap:`; keep the labels of
  `docs/spine-brief.md` so the critical path stays traceable.
- `\lean{}` — the **fully-qualified** Lean name(s), comma-separated, in Mathlib-style object-named
  namespaces (`IsGlobalField`, `NumberField.IdeleClassGroup`, `IsDedekindDomain.HeightOneSpectrum`,
  `FunctionField`, `groupCohomology`, `SeparableClosure`, `Complex`, …). **No umbrella namespace**
  (`GlobalClassFieldTheory.*` is rejected by `scripts/naming_lint.py`).
- `\leanok` — marks nodes whose declarations **already exist upstream** (Mathlib, CFT_clean or
  local-class-field-theory, e.g. `ClassFieldTheory.FormationModule`, `ClassFieldTheory.rec`,
  `LocalField.inv`, `groupCohomology.herbrandG`, `NumberField.IdeleClassGroup`). They are reused, never
  redefined, and every such name is `#check`ed against the pinned build; every other `\lean{}` name is a
  name the scaffold must realise verbatim (with a `sorry` body until proved). After a node is proved
  sorry-free and axiom-clean, `\leanok` is added to its statement and `proof` (the second sense of
  `\leanok`, proved in-repo; `blueprint_dag_check.py --lean` checks both senses against the build).
- `\uses{}` — the DAG edges. Dependencies needed to *state* a node sit in the statement; extra
  dependencies needed only by the proof sit in a `\uses{}` inside the `proof` environment. Both
  count as edges for scheduling proof tasks.
- Every node cites the NSW theorem/proposition number it formalises, and states any deviation.
