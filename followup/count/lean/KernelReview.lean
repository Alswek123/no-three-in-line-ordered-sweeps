import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `Saturated && names.contains `GridProblem do
    throw <| IO.userError "missing statement or proof module"
  let mut deps : Array Import := #[]
  let mut additions : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  for m in names do
    let path := System.FilePath.mk (toString m ++ ".olean")
    let (data, _) ← readModuleData path
    for imp in data.imports do
      unless names.contains imp.module do
        unless imp.module == `Init || imp.module == `Std || (`Mathlib).isPrefixOf imp.module do
          throw <| IO.userError s!"unexpected external dependency {imp.module}"
        unless deps.any (fun i => i.module == imp.module) do
          deps := deps.push imp
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        skipped := skipped + 1
      else
        match c with
        | .axiomInfo _ => throw <| IO.userError s!"local axiom {c.name}"
        | _ => additions := additions.insert c.name c
  let env ← importModules deps {} (trustLevel := 0)
  let targets := [`Reveal.PairLaw.identity, `Reveal.Family.symmetry, `Reveal.Atlas.lower,
    `Reveal.Atlas.legal.upper, `Reveal.Grid.block_count, `Reveal.count, `Reveal.power_saving,
    `Reveal.row_count, `Reveal.full_log, `Reveal.saturated_saving]
  for m in `Reveal.saturatedStatement :: `Reveal.countStatement :: targets do
    if env.contains m then throw <| IO.userError s!"already present {m}"
  IO.println s!"Local modules {names.length}, kernel declarations {additions.size}, unsafe/partial compiler auxiliaries skipped {skipped}"
  let checked ← Lean.Environment.replay additions env
  let some (.thmInfo info) := checked.find? `Reveal.saturated_saving
    | throw <| IO.userError "missing checked theorem"
  unless info.type.isConstOf `Reveal.saturatedStatement do
    throw <| IO.userError "target statement mismatch"
  let some (.thmInfo big) := checked.find? `Reveal.power_saving
    | throw <| IO.userError "missing general theorem"
  unless big.type.isConstOf `Reveal.countStatement do
    throw <| IO.userError "general statement mismatch"
  let ctx : Core.Context := {fileName := "",fileMap := .ofString ""}
  for name in targets do
    unless checked.contains name do throw <| IO.userError s!"missing {name}"
    let (ax,_) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO ctx {env := checked}
    unless ax.size == 3 && ax.contains `propext && ax.contains `Classical.choice && ax.contains `Quot.sound do
      throw <| IO.userError s!"unexpected axiom set {ax}"
    IO.println s!"Replayed {name}, axioms {ax}"
  IO.println "PASS kernel replay of the conditional entropy argument and the all-sizes saturation bound"
