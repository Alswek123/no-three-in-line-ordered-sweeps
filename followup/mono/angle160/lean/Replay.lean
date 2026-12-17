import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `SweepHinge && names.contains `SweepMargin && names.contains `SweepResult do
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
  let targets := [`MonoSweep.part_lerp, `MonoSweep.negative_corner, `MonoSweep.part_sum, `MonoSweep.square_sum, `MonoSweep.tangent_gap, `MonoSweep.tangent_upper, `MonoSweep.tangent_ends, `MonoSweep.secant_gap, `MonoSweep.arc_bound, `MonoSweep.rect_length, `MonoSweep.empty_cut, `MonoSweep.theta_bounds, `MonoSweep.restore, `MonoSweep.bin_upper, `MonoSweep.quad_integral, `MonoSweep.bin_integral, `MonoSweep.weighted_bin, `MonoSweep.certified_bin, `MonoSweep.pivot_bound, `MonoSweep.coordinates, `MonoSweep.same_ray, `MonoSweep.step_exists, `MonoSweep.step_unique, `MonoSweep.angle, `MonoSweep.turn_height, `MonoSweep.angular_peak, `MonoSweep.scale_mass, `MonoSweep.margin, `MonoSweep.line_margin, `MonoSweep.pi_margin, `MonoSweep.pair_margin, `MonoSweep.sweep_slack, `MonoSweep.pair_sum, `MonoSweep.Witness.bound, `MonoSweep.Witness.slack]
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
  IO.println "PASS kernel replay of the local sweep estimates"
