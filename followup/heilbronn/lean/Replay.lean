import Lean
import Lean.Replay

/-! Audit executable adapted from circles26/lean/Replay.lean. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `Heilbronn && names.contains `GeoScore && names.contains `Grid do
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
  let targets := [`Heil.eventually_badPairs, `Heil.badPairs_bound, `Heil.line_card_height, `Heil.lowPencil_card, `Heil.highPencil_four, `Heil.Risk.common_card, `Heil.Risk.vol_dual, `Heil.Mom.refined, `Heil.Mom.risk_moment, `Heil.Mom.guard_moment, `Heil.Book.disc_step, `Heil.average_exists, `Heil.Average.fair, `Heil.Average.paid, `Heil.Average.joint, `Heil.Plan.sample, `Heil.Plan.tilted, `Heil.Plan.Reach.shortfall, `Heil.Plan.Reach.total_detect, `Heil.Board.joint_coarse, `Heil.Board.joint_fine, `Heil.Board.joint_line, `Heil.Board.safe, `Heil.Board.line_loss, `Heil.Mom.stop_finite, `Heil.Mom.board_cross, `Heil.Risk.board_growth, `Heil.Risk.board_near, `Heil.Risk.board_finish, `Heil.eventually_parameters, `Heil.eventually_safe, `Heil.grid_existence, `Heil.score_tendsto, `Heil.finite_fibres, `Heil.no_recurrence]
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
  IO.println "PASS kernel replay of the discrete Heilbronn theorem"
