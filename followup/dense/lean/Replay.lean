import Lean
import Lean.Replay

/-! Audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `Dense && names.contains `DenseEnergy && names.contains `DenseAllBoards &&
      names.contains `DenseAbel && names.contains `DenseBoth do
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
  let targets := [
    `Dense.residue_inj,
    `Dense.xs_card,
    `Dense.pt_inj,
    `Dense.pts_card,
    `Dense.pts_inBoard,
    `Dense.size_bounds,
    `Dense.Geo.cast_ne,
    `Dense.Geo.sum_ne,
    `Dense.Geo.parabola,
    `Dense.Geo.two_levels,
    `Dense.Geo.one_level,
    `Dense.Geo.repeated_level,
    `Dense.Geo.distinct_levels,
    `Dense.Geo.cyclic,
    `Dense.pts_cap,
    `Dense.row_height,
    `Dense.sum_gcd_shift,
    `Dense.inverse_slope,
    `Dense.row_diagonal,
    `Dense.row_lower,
    `Dense.gcd_totient_sum,
    `Dense.count_dividing,
    `Dense.divisors_step,
    `Dense.R_totient,
    `Dense.R_step_exact,
    `Dense.R_step,
    `Dense.weight_symm,
    `Dense.energy_unordered,
    `Dense.vertex_lower,
    `Dense.energy_lower,
    `Dense.construction,
    `Dense.scales,
    `Dense.board_prime,
    `Dense.log_board,
    `Dense.growth,
    `Dense.compare_energy,
    `Dense.explicit_examples,
    `Dense.last_fit,
    `Dense.R_multiple,
    `Dense.fill_multiple,
    `Dense.budget_ge,
    `Dense.budget_log,
    `Dense.all_large_boards,
    `Dense.arbitrary_log_power,
    `Dense.no_fixed_log_power,
    `Dense.no_board_log_power,
    `Dense.dense_log_false,
    `Dense.hit_sum,
    `Dense.height_symm,
    `Dense.heightCount_unordered,
    `Dense.height_pos,
    `Dense.height_le,
    `Dense.pair_abel,
    `Dense.energy_abel,
    `Dense.reciprocal_tail,
    `Dense.energy_le_of_counts,
    `Dense.exists_height,
    `Dense.joint_transfer,
    `Dense.all_large_boards_both,
    `Dense.arbitrarily_large_both,
    `Dense.normalized_both,
    `Dense.no_normalized_height_power,
    `Dense.no_normalized_energy_power,
    `Dense.conjecture52_height_false,
    `Dense.conjecture52_energy_false]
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
  IO.println "PASS kernel replay of both dense secant counterexamples"
