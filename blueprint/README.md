# Blueprint — Global Class Field Theory

The mathematical spine lives here as a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
dependency graph: each definition/theorem is a node tagged `\lean{<decl>}` (the Lean declaration it
corresponds to) and `\uses{<labels>}` (its blueprint dependencies). The Lean scaffold under
`GlobalClassFieldTheory/` mirrors the graph one-to-one; the **gate requires every sorried decl to be
named by a `\lean{}` node** (`scripts/blueprint_anchor.py`) — no orphan scaffolding.

The specification the blueprint realises is `docs/spine-brief.md` (the operator's design input): twelve
chapters following Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields* 2nd ed., Chapter VIII (and VII
for the analytic tail), for global fields — number fields and function fields.

## Layout

- `src/content.tex` — the node graph, in twelve chapters matching the brief:
  0 Foundations (global fields, places, completions as local fields, adèles/idèles, `C_K`, S-idèles, S-units) ·
  1 Galois structure (places over places, decomposition groups ≃ local Galois groups, Frobenius) ·
  2 Cohomology of the idèle group (`H^q(J_L) = ⊕_v H^q(G_w, L_wˣ)` via Shapiro + local-cft) ·
  3 Archimedean local theory (ℝ, ℂ) · 4 First inequality (Herbrand quotients) · 5 Second inequality
  (algebraic: Kummer theory, Chevalley) · 6 `H¹(C_L)=0`, `#H²(C_L) ∣ [L:K]` · 7 Invariant map and
  Brauer–Hasse–Noether · 8 The global `FormationModule` · 9 Artin reciprocity, norm groups, existence theorem ·
  10 Ideal-theoretic forms (ray class groups, conductors, Kronecker–Weber, Hilbert class field, function-field
  constant extensions) · 11 Analytic (Hecke L-series, Chebotarev) — last, research-level, nothing in 8–10
  depends on it.
  The opening remark `rem:lean-conventions` fixes the Lean-facing conventions every node obeys (`K : Type`;
  `IsGlobalField` with number-field / function-field instances; `G_K = Gal(SeparableClosure K / K)`; places as
  `HeightOneSpectrum ⊕ InfinitePlace`; `NumberField.IdeleClassGroup` reused; `C_L` as `Rep ℤ Gal(L/K)`; the
  profinite module as a direct limit; CFT_clean's profinite layer stack; local-cft's `LocalField.*` API at
  completions; the Serre/NSW normalisation of `inv`).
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
  sorry-free and axiom-clean, `\leanok` is added to its statement and `proof`.
- `\uses{}` — the DAG edges. Dependencies needed to *state* a node sit in the statement; extra
  dependencies needed only by the proof sit in a `\uses{}` inside the `proof` environment. Both
  count as edges for scheduling proof tasks.
- Every node cites the NSW theorem/proposition number it formalises, and states any deviation.
