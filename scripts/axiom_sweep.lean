/-
Kernel-level axiom sweep for the `GlobalClassFieldTheory` project.

This is the honesty check of the CI gate: it recomputes, for every declaration
*defined in a project module* (defining module name has component-wise prefix
`GlobalClassFieldTheory`), the exact set of kernel axioms that `#print axioms`
would report, and fails if any axiom falls outside the allowed whitelist.

Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`, and `sorryAx`.
`sorryAx` is deliberately allowed: it is the footprint of the counted
blueprint-scaffold `sorry`s. Anything else — a sneaked-in `axiom foo : ...`, or
the axiom `native_decide` adds (on Lean v4.36 an auxiliary
`<decl>._native.native_decide.ax_…`; `Lean.ofReduceBool` / `Lean.trustCompiler` on
older toolchains) — is a VIOLATION.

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
along the reversed edges to the project declarations that reach it (`axiomUsers`).
This is plain graph reachability — the same answer, declaration by declaration, as a
fresh `collectAxioms` walk — in seconds.

Per-name mode (`--names`; run by the review tool `scripts/blueprint_dag_check.py --lean`,
never by the gate). For the names listed in a file, one per line, it reports whether each
name is a constant of the environment, the module defining it, and — for a project
declaration — its axioms, all from ONE `axiomUsers` walk over the listed project
declarations at once. "Project" is decided exactly as for the sweep (`isProjectDecl`, the
defining module's prefix). The environment is the root module `GlobalClassFieldTheory`
plus the modules named after the file (`Mathlib`, and the CFT_clean / local-cft modules
whose declarations the blueprint reuses). One tab-separated line per name, in the order
listed, then a count:

    NAME  <name>  MISSING
    NAME  <name>  UPSTREAM  <defining module>
    NAME  <name>  PROJECT   <defining module>  <axioms: sorted, comma-separated>
    END   <number of names>

Invocation (from the repo root):

    lake env lean --run scripts/axiom_sweep.lean                               # the gate's sweep
    lake env lean --run scripts/axiom_sweep.lean --names <file> [<module> ...] # per-name report

The sweep exits 0 on PASS, non-zero on FAIL, so a bash gate can branch on `$?`. The
per-name mode exits 0 once its report is printed; its caller judges the report.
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

/-- The module defining the imported constant `c`, via the environment's
module-index-for-decl API (`getModuleIdxFor?`) and the environment header;
`none` if `c` is not an imported constant. -/
def moduleOf? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind fun idx => env.header.moduleNames[idx.toNat]?

/-- Whether `c` is a project declaration: its defining module has prefix `projPrefix`. -/
def isProjectDecl (env : Environment) (c : Name) : Bool :=
  (moduleOf? env c).any projPrefix.isPrefixOf

/-- The names of all declarations whose defining module has prefix `projPrefix`. -/
def projectDecls (env : Environment) : Array Name :=
  env.constants.fold (init := #[]) fun acc declName _ =>
    if isProjectDecl env declName then acc.push declName else acc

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

/-- The reachability walk: for every axiom reachable from some of `roots` (in the order the
forward walk meets it), the roots that reach it. One forward walk from all roots at once
(recording the reversed edges and the axioms reached), then one backward walk per axiom
along the reversed edges. -/
def axiomUsers (kenv : Kernel.Environment) (roots : Array Name) :
    Array (Name × Array Name) := Id.run do
  -- forward walk: every constant reachable from a root, visited once
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  for d in roots do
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
  -- backward walk from each axiom: the roots that reach it
  let rootSet : Std.HashSet Name := roots.foldl (init := {}) fun s d => s.insert d
  let mut users : Array (Name × Array Name) := #[]
  for ax in axiomsReached do
    let mut found : Array Name := #[]
    let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert ax
    let mut work : Array Name := #[ax]
    while !work.isEmpty do
      let c := work.back!
      work := work.pop
      if rootSet.contains c then found := found.push c
      for p in rev.getD c #[] do
        unless seen.contains p do
          seen := seen.insert p
          work := work.push p
    users := users.push (ax, found)
  return users

/-- Result of the sweep. -/
structure Report where
  scanned    : Nat
  sorryUses  : Nat
  /-- `(declaration, offending axiom)` pairs. -/
  violations : Array (Name × Name)

/-- Run the sweep against an environment: the reachability walk `axiomUsers` from all project
declarations, then the classification of every (project declaration, axiom) pair it finds. -/
def runSweep (env : Environment) : Report := Id.run do
  let decls := projectDecls env
  let mut sorryUsers : Std.HashSet Name := {}
  let mut violations : Array (Name × Name) := #[]
  for (ax, users) in axiomUsers env.toKernelEnv decls do
    for c in users do
      if ax == ``sorryAx then
        sorryUsers := sorryUsers.insert c
      else unless allowedAxioms.contains ax do
        violations := violations.push (c, ax)
  return { scanned := decls.size, sorryUses := sorryUsers.size, violations := violations }

/-- The per-name report (see the module docstring): one line per name, in the given order.
The axioms of the listed project declarations come from one `axiomUsers` walk over all of
them; a name is echoed verbatim, as listed. -/
def nameReport (env : Environment) (names : Array String) : Array String := Id.run do
  let kenv := env.toKernelEnv
  let resolves (n : Name) : Bool := (kenv.find? n).isSome
  let proj := names.filterMap fun s =>
    let n := s.toName
    if resolves n && isProjectDecl env n then some n else none
  let mut axiomsOf : Std.HashMap Name (Array Name) := {}
  for (ax, users) in axiomUsers kenv proj do
    for c in users do
      axiomsOf := axiomsOf.alter c fun axs? => some ((axs?.getD #[]).push ax)
  let mut lines : Array String := #[]
  for s in names do
    let n := s.toName
    let line :=
      if !resolves n then s!"NAME\t{s}\tMISSING"
      else
        let m := moduleOf? env n
        let mod := (m.map toString).getD "?"
        if m.any projPrefix.isPrefixOf then
          let axs := ((axiomsOf.getD n #[]).map toString).qsort (· < ·)
          s!"NAME\t{s}\tPROJECT\t{mod}\t{",".intercalate axs.toList}"
        else s!"NAME\t{s}\tUPSTREAM\t{mod}"
    lines := lines.push line
  return lines

/-- The gate's sweep: every project declaration of the root module's closure, against the
whitelist. -/
def sweepMain : IO UInt32 := do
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

/-- The per-name mode: the names listed in `file`, against the root module plus `modules`. -/
def namesMain (file : String) (modules : List String) : IO UInt32 := do
  let names := (← IO.FS.lines file).filter (!·.isEmpty)
  let imports : Array Import :=
    #[{ module := projPrefix }] ++ modules.toArray.map fun m => { module := m.toName }
  let env ← importModules imports (opts := {})
  for line in nameReport env names do
    IO.println line
  IO.println s!"END\t{names.size}"
  return 0

end AxiomSweep

open AxiomSweep in
def main (args : List String) : IO UInt32 := do
  -- Initialize the search path from the ambient `LEAN_PATH` (set by `lake env`) so the
  -- prebuilt project / dependency oleans are found without a rebuild.
  initSearchPath (← findSysroot)
  match args with
  | [] => sweepMain
  | "--names" :: file :: modules => namesMain file modules
  | _ =>
    IO.eprintln "usage: lake env lean --run scripts/axiom_sweep.lean [--names FILE [MODULE ...]]"
    return 2
