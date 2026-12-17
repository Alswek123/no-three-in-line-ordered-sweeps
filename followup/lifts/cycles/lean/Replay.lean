import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `CutPoints && names.contains `CutResult && names.contains `CutGap do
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
  let targets := [`CutBoard.check_witness, `CutBoard.cross, `CutBoard.collide, `CutBoard.registered, `CutBoard.separate, `CutBoard.cyclic, `CutBoard.check_legal, `CutBoard.witness_legal, `CutBoard.wt_le, `CutBoard.hit_le, `CutBoard.block_bounds, `CutBoard.many_bounds, `CutBoard.present, `CutBoard.parity, `CutBoard.total_weight, `CutBoard.xor_drop, `CutBoard.distinct_board, `CutBoard.board_card, `CutBoard.valid_blocks, `CutBoard.checked_size, `CutBoard.valid_board, `CutBoard.distinct_witness, `CutBoard.inside, `CutBoard.witness_subset, `CutBoard.witness_card, `CutBoard.node00, `CutBoard.node01, `CutBoard.node02, `CutBoard.node03, `CutBoard.node04, `CutBoard.node05, `CutBoard.node06, `CutBoard.node07, `CutBoard.node08, `CutBoard.node09, `CutBoard.node10, `CutBoard.node11, `CutBoard.parity_sum, `CutBoard.inconsistent, `CutBoard.upper, `CutBoard.exact_board, `CutBoard.bound_group, `CutBoard.checked_lines, `CutBoard.unpack, `CutBoard.passes_ok, `CutBoard.mass_total, `CutBoard.cover, `CutBoard.anchor_cover, `CutBoard.mass_check, `CutBoard.cost_capacity, `CutBoard.flat_three, `CutBoard.cap_three, `CutBoard.block_cap, `CutBoard.all_caps, `CutBoard.attainable, `CutBoard.half_sum, `CutBoard.upper_fractional, `CutBoard.exact_gap]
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
  IO.println "PASS kernel replay of the finite board and supporting statements"
