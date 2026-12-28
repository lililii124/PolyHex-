import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Util.Path

/-!
A downstream runner for Lean 4.35. The search path contains only the standard
libraries and Mathlib with its dependencies. No project module is imported.
Read the complete project kernel declarations as input data, replay them in
dependency order, and inspect their dependency closure directly.
-/
open Lean

namespace Replay435

abbrev Declarations := Std.HashMap Name ConstantInfo

/-- The only allowed direct external imports in these project sources. -/
def externalModule (n : Name) : Bool :=
  [`Init, `Std, `Lean, `Mathlib].any (fun root => root.isPrefixOf n)

/-- A module in the new module system needs its entire chain of three parts.
The last part includes all private declarations and complete proof terms.
Legacy modules compiled with 4.35 have exactly one self-contained part. -/
def readProject (file : System.FilePath) : IO ModuleData := do
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  let hasServer ← server.pathExists
  let hasPrivate ← priv.pathExists
  unless hasServer == hasPrivate do
    throw <| IO.userError s!"Incomplete module parts for {file}"
  let files := if hasPrivate then #[file, server, priv] else #[file]
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back?
    | throw <| IO.userError s!"Missing module data for {file}"
  for (part, _) in parts do
    unless part.isModule == hasPrivate && part.imports == data.imports do
      throw <| IO.userError s!"Inconsistent or missing module parts for {file}"
  unless data.constNames.size == data.constants.size do
    throw <| IO.userError s!"Malformed constant table in {file}"
  return data

/-- Do not rely on stored axiom summaries. The type and full value of each
constant, including theorem and opaque bodies, are visited by FoldConsts. -/
def checkClosure (env : Kernel.Environment) (roots : Array Name) : IO Unit := do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Non-kernel dependency {n}"
    if ci.isAxiom then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throw <| IO.userError s!"Additional axiom {n}"
      axioms := axioms.insert n
    for m in ci.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
  IO.println s!"Transitive dependencies including roots {seen.toList.length}"
  IO.println s!"Axioms {axioms.toList.map Name.toString |>.mergeSort}"

/-- Same restrictive compiler-name convention as the baseline runner.
No theorem, axiom, inductive package, or reachable dependency can be excluded. -/
def stageAuxiliary (ci : ConstantInfo) : Bool :=
  ci.isDefinition && ["._cstage", "._spec_", "._elambda_", "._unsafe_rec"].any
    (fun marker => ci.name.toString.contains marker)

def run (dir list : String) (requireTargets : Bool) : IO Unit := do
  unless Lean.versionString == "4.35.0" do
    throw <| IO.userError s!"Expected Lean 4.35.0, got {Lean.versionString}"
  IO.println s!"Lean {Lean.versionString} {Lean.githash}"
  initSearchPath (← findSysroot)
  let lines := ((← IO.FS.readFile list).splitOn "\n").map (fun s => s.trimAscii.toString)
  let names := (lines.filter (· != "")).map String.toName
  if names.isEmpty then throw <| IO.userError "Empty project"
  let mut groups : Array (Name × Declarations) := #[]
  let mut ext : Array Import := #[]
  let mut decls : Declarations := {}
  let mut placed : NameSet := {}
  let mut duplicates := 0
  let mut skipped := 0
  let mut theorems := 0
  let mut multipart := 0
  let mut roots : Array Name := #[]
  for n in names do
    if n.isAnonymous || !n.isAtomic || externalModule n || placed.contains n then
      throw <| IO.userError s!"Unexpected project module {n}"
    let file := (System.FilePath.mk dir) / (n.toString ++ ".olean")
    let data ← readProject file
    if data.isModule then multipart := multipart + 1
    for dep in data.imports do
      if externalModule dep.module then
        unless ext.any (·.module == dep.module) do
          ext := ext.push { module := dep.module }
      else
        unless placed.contains dep.module do
          throw <| IO.userError s!"Missing or out-of-order import {dep.module} in {n}"
    let mut here : Declarations := {}
    for key in data.constNames, c in data.constants do
      unless key == c.name do throw <| IO.userError s!"Malformed constant name in {n}"
      if c.isAxiom then throw <| IO.userError s!"Project axiom {c.name}"
      if let .quotInfo _ := c then throw <| IO.userError s!"Project quotient {c.name}"
      if c.isUnsafe || c.isPartial then
        unless stageAuxiliary c do
          throw <| IO.userError s!"Unexpected unsafe or partial declaration {c.name}"
        skipped := skipped + 1
        continue
      if let some old := decls[c.name]? then
        unless old.isTheorem && c.isTheorem && old == c do
          throw <| IO.userError s!"Conflicting project declaration {c.name} in {n}"
        duplicates := duplicates + 1
      else
        decls := decls.insert c.name c
        here := here.insert c.name c
        roots := roots.push c.name
        if c.isTheorem then theorems := theorems + 1
    placed := placed.insert n
    groups := groups.push (n, here)
  IO.println s!"Project modules {names.length}"
  IO.println s!"Modules with private parts {multipart}"
  IO.println s!"Repeated theorem records {duplicates}"
  IO.println s!"Compiler-stage auxiliaries excluded {skipped}"
  IO.println s!"Distinct project declarations {decls.size}"
  IO.println s!"Theorem declarations {theorems}"
  if roots.isEmpty then throw <| IO.userError "No logical declarations found"
  let base ← importModules ext {} (trustLevel := 0) (loadExts := false) (level := .private)
  for n in names do
    if (base.getModuleIdx? n).isSome then throw <| IO.userError s!"Imported project module {n}"
  let mut env := base.toKernelEnv
  for n in roots do
    if (env.find? n).isSome then throw <| IO.userError s!"Already present {n}"
  let trace ← IO.getEnv "POLYHEX_REPLAY_LOG"
  for (n, group) in groups do
    try
      -- Standard Lean 4.35 replay checks each declaration with addDeclCore.
      -- Constructors and recursors are compared with the kernel-generated ones.
      env ← env.replay group
    catch ex =>
      throw <| IO.userError s!"Kernel rejected module {n}\n{ex}"
    for (key, original) in group do
      let some checked := env.find? key | throw <| IO.userError s!"Skipped {key}"
      unless original == checked do
        throw <| IO.userError s!"Changed declaration {key} in {n}"
    if let some path := trace then
      let used ← IO.getNumHeartbeats
      IO.FS.withFile path .append fun h => h.putStrLn s!"{n} {group.size} {used}"
  let mut targets : Array Name := #[]
  if requireTargets || placed.contains `TOPP27 then
    targets := #[
      `PolyHex.Prescribed.Unnumbered.alternates_of_simply_connected,
      `PolyHex.Prescribed.Unnumbered.all_boundary_cycles_even,
      `PolyHex.Prescribed.Unnumbered.boundary_parity_of_simply_connected,
      `PolyHex.Prescribed.Unnumbered.cycles_iff_even_of_simply_connected,
      `PolyHex.Prescribed.Unnumbered.topp27,
      `PolyHex.Prescribed.Unnumbered.topp27_sufficiency,
      `PolyHex.Prescribed.Unnumbered.topp27_simultaneous]
  if requireTargets || placed.contains `TOPP27Geometry then
    targets := targets.push `PolyHex.Prescribed.Unnumbered.topp27_explicit_geometry
  for target in targets do
    let some (.thmInfo _) := decls[target]?
      | throw <| IO.userError s!"Missing theorem {target}"
    IO.println s!"Replayed theorem {target}"
  checkClosure env roots
  IO.println "Kernel replay passed"

end Replay435

def main (args : List String) : IO Unit := do
  match args with
  | [dir, list] => Replay435.run dir list false
  | [dir, list, "--require-topp27"] => Replay435.run dir list true
  | _ => throw <| IO.userError "Expected an object directory and a module list [--require-topp27]"
