import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `TorBasic && names.contains `CubeTotal && names.contains `CubeArea do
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
  let targets := [`TorusSix.line_iff, `TorusSix.cap_iff, `Cube27.necessary, `Cube27.triples_ok, `Cube27.attained, `Cube27.line_of, `Cube27.planar, `Cube27.all_budget, `Cube27.sub_two, `Cube27.peak_simple, `Cube27.peak_three, `Cube27.pattern, `Cube27.turn_full, `Cube27.normal, `Cube27.Block.step_sum, `Cube27.Block.weight, `Cube27.horizontal_bad, `Cube27.no_one, `Cube27.forbid_five, `Cube27.two_rows, `Cube27.PairRows.front, `Cube27.PairRows.weighted, `Cube27.PairRows.quartet_a, `Cube27.PairRows.quartet_g, `Cube27.PairRows.relation, `Cube27.PairRows.total_low, `Cube27.PairRows.total_high, `Cube27.PairRows.contradiction, `Cube27.no_two, `Cube27.upper, `Cube27.torus_27, `Cube27.projected_27, `Cube27.bounded_iff, `Cube27.orbit_27, `Cube27.area_implies_cap, `Cube27.area_witness, `Cube27.area_27]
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
  IO.println "PASS kernel replay of the exact value on the 27 by 27 torus"
