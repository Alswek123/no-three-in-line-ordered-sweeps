import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `FareyBase && names.contains `FareyCover && names.contains `FareyAngle do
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
  let targets := [`Separation.apart_swap, `Separation.couples_mem, `Separation.count_inj, `Separation.couples_bound, `Separation.split_vec, `Separation.on_ray, `Separation.distances, `Separation.code_of_collinear, `Separation.coded_det, `Separation.block_count, `Separation.block_mem, `Separation.loose_bound, `Separation.tight_bound, `Separation.piece_bound, `Separation.pool_bound, `Separation.pool_mem, `Separation.six_size, `Separation.five_size, `Separation.six_bound, `Separation.five_bound, `Separation.six_cover, `Separation.five_cover, `Separation.avoidance, `Separation.trim_sub, `Separation.trim_cost, `Separation.trim_works, `Separation.hit_mean, `Separation.price, `Separation.expected_cost, `Separation.extraction, `Separation.same_line, `Separation.two_kinds, `Separation.combined, `Separation.price_log, `Separation.logarithmic_extraction, `Separation.realize, `Separation.same_height, `Separation.apart_bound, `Separation.Good.product, `Separation.gap_estimates, `Separation.large_unique, `Separation.smallBlock_bound, `Separation.small_size, `Separation.small_bound, `Separation.small_cover, `Separation.wide_delete, `Separation.keep_sub, `Separation.keep_valid, `Separation.wide_cost, `Separation.keep_cost, `Separation.tall, `Separation.short_forces_tall, `Separation.Far.unique, `Separation.Far.dichotomy, `Separation.Far.directions, `Separation.Far.shapes, `Separation.one_label_unique, `Separation.direction_case, `Separation.shape_case, `Separation.Triple.reduced, `Separation.match_code, `Separation.dir_code, `Separation.raw_cases, `Separation.Rare.label, `Separation.all_directions, `Separation.all_ratios, `Separation.grid_labels, `Separation.volume_le, `Separation.gap_le, `Separation.global_gap, `Separation.incident_gap, `Separation.incident_labels]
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
  IO.println "PASS kernel replay of the determinant separation of collinear triples"
