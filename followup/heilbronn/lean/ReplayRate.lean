import Lean
import Lean.Replay

/-! Audit executable adapted from circles26/lean/Replay.lean. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `HeilbronnRate && names.contains `GeoScore && names.contains `Grid do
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
  let targets := [`Heil.RateRisk.eventually_badPairs, `Heil.RateRisk.harmonic_bound, `Heil.RateRisk.degree_of, `Heil.RateRisk.touches_card, `Heil.Rate.exceptional, `Heil.Rate.risk_moment, `Heil.Rate.loss_power, `Heil.Rate.loss, `Heil.Rate.aim_cost, `Heil.Rate.cut, `Heil.Rate.board_sharp, `Heil.Rate.pool_degree, `Heil.Rate.growth, `Heil.Risk.rate_B_le_R, `Heil.Risk.eventually_rate_nearRoom, `Heil.Mom.qCoeff_growth, `Heil.Mom.qBudget_rate, `Heil.Mom.haltCost_rate, `Heil.Mom.eventually_board_cross_rate, `Heil.Board.eventually_rateLineRoom, `Heil.Board.rate_line_loss, `Heil.Board.safe, `Heil.Average.joint, `Heil.Plan.tilted, `Heil.Plan.sample, `Heil.Plan.Reach.total_detect, `Heil.Board.joint_fine, `Heil.Risk.finish, `Heil.rate_parameters, `Heil.rate_safe, `Heil.log_grid_existence, `Heil.score_log_eighth, `Heil.score_rate_ratio, `Heil.score_tendsto_of_rate, `Heil.finite_fibres_of_rate]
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
  IO.println "PASS kernel replay of the logarithmic Heilbronn theorem"
