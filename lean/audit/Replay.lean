import Lean.Replay
import Lean.Util.CollectAxioms

/- This executable is independent of the proof imports. Only the toolchain's
   Std is imported into the destination environment. -/
open Lean

private def targets : List Name :=
  [`Linial.Construction.adjacency_agrees, `Linial.family_six,
   `Linial.exact_cds_six, `Linial.threshold_six,
   `Linial.unbounded_deficit, `Linial.not_linial_six]

private def checkAxioms (env : Environment) (names : List Name) : IO (Array Name) := do
  let mut state : CollectAxioms.State := {}
  for name in names do
    let (_, next) := ((CollectAxioms.collect name).run env).run state
    state := next
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected dependency: {ax}"
  return state.axioms

def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Std}] {} (trustLevel := 0)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in modules do
    let (data, _) ← readModuleData (← findOLean mod.toName)
    let before := decls.size
    for ci in data.constants do
      -- Match Environment.replay's logical domain. Compiled implementations
      -- are never added to the destination environment.
      if ci.isUnsafe || ci.isPartial then continue
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Unexpected project declaration: {ci.name}"
      if base.contains ci.name then
        throw <| IO.userError s!"Already in the base environment: {ci.name}"
      -- Multiple modules can generate the very same equation theorem.
      if let some prev := decls[ci.name]? then
        match prev, ci with
        | .thmInfo a, .thmInfo b =>
          if a == b then
            IO.println s!"  {mod}: identical repeated theorem {ci.name}"
            continue
        | _, _ => pure ()
        throw <| IO.userError s!"Conflicting declarations: {ci.name}"
      decls := decls.insert ci.name ci
    IO.println s!"  {mod}: {decls.size - before} new logical declarations"
  let logical := decls.keys
  let result ← Environment.replay decls base
  for name in logical do
    unless (result.checked.get.find? name).isSome do
      throw <| IO.userError s!"Missing after kernel replay: {name}"
  let union ← checkAxioms result logical
  IO.println s!"Kernel replay passed for {logical.length} logical declarations. Axiom union: {union}"
  for name in targets do
    unless logical.contains name && (result.checked.get.find? name matches some (.thmInfo _)) do
      throw <| IO.userError s!"Missing theorem: {name}"
    IO.println s!"  {name}: {← checkAxioms result [name]}"
