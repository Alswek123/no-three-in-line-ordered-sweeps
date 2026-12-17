import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `TorBasic && names.contains `PowPeriod && names.contains `SqPeriod do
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
  let targets := [`TorusSix.line_iff, `TorusSix.cap_iff, `TorusPower.full_graph, `TorusPower.room_lower, `TorusPower.Graph.budget, `TorusPower.necessary, `TorusPower.binary_lower, `TorusPower.odd_lower, `TorusPower.pull_back, `TorusPower.obstruction, `TorusPower.no_collision, `TorusPower.single, `TorusPower.double_cap, `TorusPower.fill, `TorusPower.dyadic, `TorusPower.odd_threshold, `TorusPower.cut, `TorusPower.Threshold.which, `TorusPower.Threshold.periods, `TorusPower.binary_periods, `TorusPower.binary_period, `TorusPower.odd_period, `TorusPower.Square.parity, `TorusPower.Square.lower_count, `TorusPower.Square.tight_exists, `TorusPower.Square.beam_ub, `TorusPower.Square.beam_lb, `TorusPower.Square.even_cell, `TorusPower.Square.even_beam, `TorusPower.Square.impossible, `TorusPower.no_four, `TorusPower.odd_square_full, `TorusPower.odd_square_threshold, `TorusPower.odd_square_all, `TorusPower.odd_square_periods, `TorusPower.odd_square_period]
  for m in targets do
    if env.contains m then throw <| IO.userError s!"already present {m}"
  IO.println s!"Local modules {names.length}, kernel declarations {additions.size}, unsafe/partial compiler auxiliaries skipped {skipped}"
  let checked ← Lean.Environment.replay additions env
  let ctx : Core.Context := {fileName := "",fileMap := .ofString ""}
  for name in targets do
    let some (.thmInfo _) := checked.find? name
      | throw <| IO.userError s!"missing checked theorem {name}"
    let (ax,_) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO ctx {env := checked}
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throw <| IO.userError s!"unexpected axiom set {ax}"
    IO.println s!"Replayed {name}, axioms {ax}"
  IO.println "PASS kernel replay of the prime power and prime-square period statements"
