# Global Class Field Theory

Lean 4 / Mathlib formalisation of **global class field theory** — for global fields, number fields and
global function fields alike — by the cohomological route of Neukirch–Schmidt–Wingberg, *Cohomology of
Number Fields* (2nd ed., Chapters VIII and VII).

The abstract theory is not redone here: the repository instantiates the abstract class formations of
[`CFT_clean`](https://github.com/mathlib-initiative/CFT_clean) (`ClassFieldTheory.FormationModule`,
the reciprocity map `ClassFieldTheory.rec`, Tate–Nakayama duality, Herbrand quotients) on the idèle class
groups `C = lim_L C_L`, using the local class field theory of
[`local-class-field-theory`](https://github.com/mathlib-initiative/local-class-field-theory) at every
completion `K_v`. The deliverables, in blueprint order: the global formation module and the Artin
reciprocity map `C_K → G_K^{ab}`; the Albert–Brauer–Hasse–Noether exact sequence `0 → Br K → ⊕_v Br K_v → ℚ/ℤ → 0`
and the Hasse norm theorem; the existence theorem (norm groups = open subgroups of finite index of `C_K`);
the ideal-theoretic reciprocity law (ray class groups, conductors, the Artin map on ideals, Kronecker–Weber,
the Hilbert class field); and, last and analytic, the Chebotarev density theorem.

## Method

- **Blueprint-first.** `docs/spine-brief.md` is the mathematical specification (the NSW dependency DAG, the
  module layout, the hard nodes, the Lean-facing conventions). `blueprint/src/content.tex` realises it as a
  leanblueprint DAG whose nodes name their Lean declarations (`\lean{}`) and dependencies (`\uses{}`); every
  `sorry` in the tree is an honest, blueprint-anchored hole, and the sorry census may only fall.
- **Upstream-ready from day one.** Strict Mathlib naming — there is no project namespace; declarations live
  where Mathlib would put them (`IsGlobalField`, `NumberField.IdeleClassGroup`, `IsDedekindDomain.HeightOneSpectrum`,
  `FunctionField`, `groupCohomology`, `SeparableClosure`, …) — the Mathlib standard linter set is on and **any
  own-module warning fails the gate**. Missing Mathlib infrastructure (local fields at completions, the Galois
  action on idèle class groups, non-cyclic Kummer theory, ray class groups, archimedean local class field
  theory, function-field adeles, …) is built here under the namespace it would occupy upstream and recorded
  in `dashboard/upstream-suggestions.md`.
- **Technical debt is tracked, never hidden, and cleaned when touched.** `dashboard/SUMMARY.md` is the live
  tracker (sorry frontier, strict debt, the pinned dependencies and their own debt headline counts);
  `TechDebt.md` is the reviewer-owned ledger — playbook, field notes, log, Mathlib TODOs — and every review
  also reads the dependencies' ledgers, because their debt is our exposure. Every strict marker site must be
  annotated (`dashboard/annotations.json`) or the gate fails.
- **Dependency changes go upstream.** When the right fix lives in CFT_clean or local-class-field-theory, a
  patch proposal is filed under `upstream/<cft|local-cft>/`, verified against the dependency's own gate
  (`scripts/upstream_check.sh`), reviewed, and turned into a pull request on that repository; the pins here
  move only by an operator pin bump.

## Building

Both dependencies are **private** repositories, required over git (SSH, needs repo access) and pinned by
`lake-manifest.json` to exact `main` commits; Mathlib and the other transitive dependencies are taken from the
dependency manifests, so this repo always builds against exactly the Mathlib they were built against.

```
lake exe cache get   # Mathlib oleans
lake build           # compiles CFT_clean and local-class-field-theory from source (a few minutes on a large box)
bash scripts/global-cft-gate.sh
```

- Toolchain: `leanprover/lean4:v4.36.0`
- CFT_clean: `79ff3682002c2e8a5af3d399d23bbfef71361397` (`main`, 2026-11-23: PRs #62–#65 from this repo's proposals)
- local-class-field-theory: `06df5981f6ba640f3faa05f481846cdcd1838f05` (`main`, 2026-11-23: PRs #2–#4 from this repo's proposals)
- Mathlib: `6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9` (master 2026-11-19, the last `v4.36.0`-toolchain commit)

The pins are mirrored in `scripts/.dependency-pins`; the gate refuses a tree whose manifest disagrees with it.

## Status

Scaffold: the blueprint (`gcft-00-blueprint`) is realised as a sorried Lean scaffold (`gcft-01-scaffold`) —
52 modules under `GlobalClassFieldTheory/`, every declaration NSW-faithful and anchored to its `\lean{}` node,
the census baseline set to the scaffold total — and the gate passes; `gcft-02-nodetasks` turns the DAG into proof
tasks. The sorry census, strict debt and the dependency pins are in `dashboard/SUMMARY.md`.
