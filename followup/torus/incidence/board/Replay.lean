import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `CGridResult && names.contains `CGridArea && names.contains `Modulus && names.contains `TorBasic && names.contains `CSqBound && names.contains `CSqAsymp do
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
  let targets := [`TorusSix.line_iff, `TorusSix.cap_iff, `TorusCount.exists_bundle, `TorusCount.Frame.score_bound, `TorusCount.energy_lower, `TorusCount.energy_finer, `TorusCount.Bundle.overlap, `TorusCount.square, `TorusCount.cap_square, `TorusCount.blend_lower, `TorusCount.blended_cost, `TorusCount.rectangular, `TorusCount.cap_rectangular, `TorusCount.fewer, `TorusCount.two_by_one, `TorusCount.colour_bound, `TorusCount.cap_colour, `TorusCount.divisor_bound, `TorusCount.square_many, `TorusCount.colour_many, `TorusCount.cap_limit, `TorusCount.supersaturation, `TorusCount.all_lengths, `Prellberg.conjecture_one, `Prellberg.gap_four, `Rectangle.modular_four, `Rectangle.modular_excess, `TorusCount.mono_image, `TorusCount.stripes, `TorusCount.even_floor, `TorusCount.odd_blocks, `TorusCount.near_both, `TorusCount.four_targets, `TorusCount.checkerboard_targets, `TorusCount.finite_area, `TorusCount.area_exists, `TorusCount.all_areas]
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
  IO.println "PASS kernel replay of the torus, area and checkerboard statements"
