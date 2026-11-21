/-
Kernel-level axiom sweep for the `GlobalClassFieldTheory` project.

This is the honesty check of the CI gate: it recomputes, for every declaration
*defined in a project module* (defining module name has component-wise prefix
`GlobalClassFieldTheory`), the exact set of kernel axioms that `#print axioms`
would report, and fails if any axiom falls outside the allowed whitelist.

Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`, and `sorryAx`.
`sorryAx` is deliberately allowed: it is the footprint of the counted
blueprint-scaffold `sorry`s. Anything else — a sneaked-in `axiom foo : ...`, or
the `Lean.ofReduceBool` / `Lean.trustCompiler` pulled in by `native_decide` — is a
VIOLATION.

Modules from the `cft` package (`CFT.*`) and Mathlib (`Mathlib.*`, `Lean.*`, …)
are NOT project modules and are excluded from the sweep.

How the axiom sets are computed. The axioms of a declaration `d` are the axiom
constants reachable from `d` in the kernel dependency graph whose edges are exactly
the ones `Lean.CollectAxioms.collect` walks (the constants of the type and, for
definitions/theorems/opaques, of the value; the constructors of an inductive type).
Calling `Lean.collectAxioms` once per project declaration on an environment imported
without extension data re-walks the whole Mathlib/CFT_clean closure for every
declaration (12 minutes for the ~1000 declarations of the scaffold); instead the graph
is walked ONCE from all project declarations, and each axiom found is propagated back
along the reversed edges to the project declarations that reach it. This is plain
graph reachability — the same answer, declaration by declaration, as a fresh
`collectAxioms` walk — in seconds.

Invocation (from the repo root):

    lake env lean --run scripts/axiom_sweep.lean

Exits 0 on PASS, non-zero on FAIL, so a bash gate can branch on `$?`.
-/
import Lean

open Lean

namespace AxiomSweep

/-- The project module prefix. Only declarations whose *defining module* has this
as a component-wise `Name` prefix are swept. -/
def projPrefix : Name := `GlobalClassFieldTheory

/-- Axioms that are allowed to appear in project declarations.
`sorryAx` is whitelisted (counted blueprint scaffold); everything else outside this
list is a violation. -/
def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]

/-- The names of all declarations whose defining module has prefix `projPrefix`.
Uses the environment's module-index-for-decl API (`getModuleIdxFor?`) and maps the
index to a module name via the environment header. -/
def projectDecls (env : Environment) : Array Name :=
  let moduleNames := env.header.moduleNames
  env.constants.fold (init := #[]) fun acc declName _ =>
    match env.getModuleIdxFor? declName with
    | some idx =>
      if h : idx.toNat < moduleNames.size then
        if projPrefix.isPrefixOf moduleNames[idx.toNat] then acc.push declName else acc
      else acc
    | none => acc

/-- Whether `c` is an axiom, and the constants `Lean.CollectAxioms.collect` walks from `c`:
the constants of the type, of the value (definitions, theorems, opaques), and the
constructors (inductive types); looked up, as `collect` does, in the kernel environment. -/
def edges (kenv : Kernel.Environment) (c : Name) : Bool × Array Name :=
  match kenv.find? c with
  | some (.axiomInfo v)  => (true, v.type.getUsedConstants)
  | some (.defnInfo v)   => (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.thmInfo v)    => (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.opaqueInfo v) => (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.quotInfo _)   => (false, #[])
  | some (.ctorInfo v)   => (false, v.type.getUsedConstants)
  | some (.recInfo v)    => (false, v.type.getUsedConstants)
  | some (.inductInfo v) => (false, v.type.getUsedConstants ++ v.ctors.toArray)
  | none                 => (false, #[])

/-- Result of the sweep. -/
structure Report where
  scanned    : Nat
  sorryUses  : Nat
  /-- `(declaration, offending axiom)` pairs. -/
  violations : Array (Name × Name)

/-- Run the sweep against an environment: one forward walk from all project declarations
(recording the reversed edges and the axioms reached), then one backward walk per axiom. -/
def runSweep (env : Environment) : Report := Id.run do
  let kenv := env.toKernelEnv
  let decls := projectDecls env
  -- forward walk: every constant reachable from a project declaration, visited once
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  for d in decls do
    unless visited.contains d do
      visited := visited.insert d
      stack := stack.push d
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut axiomsReached : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    let (isAx, out) := edges kenv c
    if isAx then axiomsReached := axiomsReached.push c
    for d in out do
      rev := rev.alter d fun preds? => some ((preds?.getD #[]).push c)
      unless visited.contains d do
        visited := visited.insert d
        stack := stack.push d
  -- backward walk from each axiom: the project declarations that reach it
  let projSet : Std.HashSet Name := decls.foldl (init := {}) fun s d => s.insert d
  let mut sorryUsers : Std.HashSet Name := {}
  let mut violations : Array (Name × Name) := #[]
  for ax in axiomsReached do
    let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert ax
    let mut work : Array Name := #[ax]
    while !work.isEmpty do
      let c := work.back!
      work := work.pop
      if projSet.contains c then
        if ax == ``sorryAx then
          sorryUsers := sorryUsers.insert c
        else unless allowedAxioms.contains ax do
          violations := violations.push (c, ax)
      for p in rev.getD c #[] do
        unless seen.contains p do
          seen := seen.insert p
          work := work.push p
  return { scanned := decls.size, sorryUses := sorryUsers.size, violations := violations }

end AxiomSweep

open AxiomSweep in
def main : IO UInt32 := do
  -- Initialize the search path from the ambient `LEAN_PATH` (set by `lake env`) so the
  -- prebuilt project / dependency oleans are found without a rebuild.
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := projPrefix }] (opts := {})
  let report := runSweep env
  if report.violations.isEmpty then
    IO.println s!"AXIOM SWEEP PASS — {report.scanned} project decls scanned, {report.sorryUses} use sorryAx"
    return 0
  else
    IO.eprintln s!"Axiom whitelist: {AxiomSweep.allowedAxioms}"
    for (declName, ax) in report.violations do
      IO.eprintln s!"VIOLATION: {declName} → {ax}"
    IO.eprintln s!"AXIOM SWEEP FAIL — {report.violations.size} disallowed axiom dependency(ies) across {report.scanned} project decls scanned"
    return 1
