import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `RowDef && names.contains `RowGap && names.contains `RowBridge do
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
  let targets := [`RowPacking.wt_le, `RowPacking.hit_le, `RowPacking.total_weight, `RowPacking.flat_three, `RowPacking.cap_three, `RowPacking.on_flat, `RowPacking.to_lp, `RowPacking.distinct, `RowPacking.monochrome, `RowPacking.proj_first, `RowPacking.proj_second, `RowPacking.size, `RowPacking.in_board, `RowPacking.pick_size, `RowPacking.pick_free, `RowPacking.cost_test, `RowPacking.lp_sum, `RowPacking.integer_bound, `RowPacking.fractional_bound, `RowPacking.exact_nine, `RowPacking.quad_pos, `RowPacking.quad_exp, `RowPacking.quad_factor, `RowPacking.quad_product, `RowPacking.exists_small, `RowPacking.normaliser, `RowPacking.finite_choice, `RowPacking.survives, `RowPacking.split_ratio, `RowPacking.split_exp, `RowPacking.inverse_growth, `RowPacking.omit_growth, `RowPacking.pair_drift, `RowPacking.square_sum, `RowPacking.variance_identity, `RowPacking.shared_bound, `RowPacking.two_parts, `RowPacking.grid_divisor, `RowPacking.same_residue, `RowPacking.rank_two, `RowPacking.shear, `RowPacking.scale_two, `RowPacking.block_loss, `RowPacking.path_loss, `RowPacking.fractional_path, `RowPacking.cycle_cap, `RowPacking.exact_link, `RowPacking.alternating, `RowPacking.true_loss, `RowPacking.narrower, `RowPacking.all_signs, `RowPacking.boundary_growth, `RowPacking.small_rep, `RowPacking.cross_amount, `RowPacking.residue_margin, `RowPacking.route, `RowPacking.offset, `RowPacking.even_and_odd, `RowPacking.bounded_restrict, `RowPacking.bounded_enlarge, `RowPacking.unchanged, `RowPacking.relocate, `RowPacking.extended_box, `RowPacking.full_lp, `RowPacking.shifted, `RowPacking.bound_iff, `RowPacking.shifted_line, `RowPacking.fibre, `RowPacking.cover_displacements, `RowPacking.count_displacements, `RowPacking.bridge]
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
  IO.println "PASS kernel replay of the finite lemmas on row packing and permutations"
