-- SPDX-License-Identifier: Apache-2.0
import Lean
import Lean.Replay

/-!
After `lake build`, run `lake env lean --run ReplayProject.lean` at the project root.
Read the compiled project without importing it into the starting environment.
The pinned Lean kernel rechecks its declarations against the imported dependencies.
-/

open Lean

private def isProject (n : Name) : Bool := (`VortexSheets).isPrefixOf n

/-- Check the principal results by name as well as traversing every source.
This also catches a missing theorem when its file and import disappear together.
Use name literals so that the driver never imports the project itself. -/
private def requiredTheorems : Array Name := #[
  `VortexSheets.no_prandtl_munk_limit,
  `VortexSheets.no_prandtl_munk_signed_patches,
  `VortexSheets.prandtl_munk_variation_tendsto_atTop,
  `VortexSheets.LineData.Nonzero.classification,
  `VortexSheets.exists_controlled_approximation,
  `VortexSheets.joint_approximation,
  `VortexSheets.signedLine_eval,
  `VortexSheets.signedLine_indicator,
  `VortexSheets.signedLine_nonzero,
  `VortexSheets.fields_uniform_of_generators,
  `VortexSheets.classify_with_frame_fields,
  `VortexSheets.straight_limits,
  `VortexSheets.straight_limits_converse]

private def checkTheorems (lookup : Name → Option ConstantInfo) : IO Unit := do
  for n in requiredTheorems do
    unless lookup n matches some (.thmInfo _) do
      throw (IO.userError s!"Missing required theorem: {n}")

/-- Follow the umbrella module's imports, then check coverage against the sources.
Unreferenced build artifacts are never inputs. -/
private def readProject : IO (Array Import × Array ConstantInfo) := do
  let mut pending := #[`VortexSheets]
  let mut seen : NameSet := {}
  let mut deps : Array Import := #[]
  let mut decls := #[]
  while !pending.isEmpty do
    let mod := pending.back!
    pending := pending.pop
    if seen.contains mod then continue
    seen := seen.insert mod
    let source := modToFilePath "." mod "lean"
    unless ← source.pathExists do throw (IO.userError s!"Missing source: {source}")
    let path := modToFilePath ".lake/build/lib/lean" mod "olean"
    unless ← path.pathExists do throw (IO.userError s!"Missing {path}. Run lake build first.")
    let (data, _) ← readModuleData path
    -- Split module files would require loading private declarations separately.
    if data.isModule then throw (IO.userError s!"Unsupported split module: {mod}")
    decls := decls ++ data.constants
    for i in data.imports do
      if isProject i.module then
        pending := pending.push i.module
      else if !deps.any (·.module == i.module) then
        deps := deps.push i
  forEachModuleInDir "VortexSheets" fun suffix => do
    let mod := `VortexSheets ++ suffix
    unless seen.contains mod do throw (IO.userError s!"Unimported project source: {mod}")
  IO.println s!"Project modules: {seen.toList.length}, external imports: {deps.size}"
  return (deps, decls)

/-- Check the union of the transitive dependencies of all project constants. -/
private def checkClosure (env : Environment) (roots : Array Name) : IO Unit := do
  let mut stack := roots
  let mut visited : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some decl := env.find? n | throw (IO.userError s!"Missing declaration: {n}")
    if decl matches .axiomInfo _ then axioms := axioms.insert n
    for m in decl.getUsedConstantsAsSet do
      if !visited.contains m then stack := stack.push m
  IO.println s!"Dependencies including roots: {visited.size}, axioms: {axioms.toList}"
  let expected := [`propext, `Classical.choice, `Quot.sound]
  unless axioms.toList.length == expected.length && expected.all axioms.contains do
    throw (IO.userError "Unexpected axiom set")

private abbrev Decls := Std.HashMap Name ConstantInfo

/-- Different modules can emit the same theorem name. Keep each further occurrence
for a new pass, grouping replacements for distinct names into the same pass. -/
private def collectPasses (decls : Array ConstantInfo) : IO (Decls × Array Decls) := do
  let mut entries : Decls := {}
  let mut alternatives : Array Decls := #[]
  for decl in decls do
    -- Lean.Replay skips unsafe and partial declarations. Reject them up front.
    if decl.isUnsafe || decl.isPartial then
      throw (IO.userError s!"Unsafe or partial declaration: {decl.name}")
    if decl matches .axiomInfo _ then throw (IO.userError s!"Project axiom: {decl.name}")
    if let some old := entries[decl.name]? then
      unless (old matches .thmInfo _) && (decl matches .thmInfo _) && old.type == decl.type &&
             old.levelParams == decl.levelParams && old.all == decl.all do
        throw (IO.userError s!"Incompatible declarations for {decl.name}")
      let mut i := 0
      while i < alternatives.size && alternatives[i]!.contains decl.name do
        i := i + 1
      if i == alternatives.size then alternatives := alternatives.push {}
      alternatives := alternatives.set! i (alternatives[i]!.insert decl.name decl)
    else
      entries := entries.insert decl.name decl
  IO.println s!"Distinct constants: {entries.size}, repeated occurrences: {decls.size - entries.size}"
  return (entries, alternatives)

def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw (IO.userError "Usage: lake env lean --run ReplayProject.lean")
  initSearchPath (← findSysroot)
  let (deps, decls) ← readProject
  let (entries, alternatives) ← collectPasses decls
  checkTheorems (fun n => entries[n]?)
  IO.println s!"Required theorems: {requiredTheorems.size}"
  let base ← importModules deps {}
  if base.header.moduleNames.any isProject then
    throw (IO.userError "A dependency imported a project module")
  let roots := entries.keys.toArray
  for n in roots do
    if (base.find? n).isSome then throw (IO.userError s!"Overlap with base: {n}")
  let mut checked := 0
  let passes : Array Decls := #[{}] ++ alternatives
  for alt in passes do
    let mut current := entries
    for (n, v) in alt do current := current.insert n v
    IO.println s!"Replaying {current.size} constants with {alt.size} replacements"
    let rebuilt ← base.replay current
    checkTheorems (fun n => rebuilt.find? n)
    checkClosure rebuilt roots
    checked := checked + alt.size
  unless entries.size + checked == decls.size do
    throw (IO.userError "Unchecked theorem occurrences")
  IO.println "All kernel replays finished."
