import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `ArcReserve && names.contains `ArcConsequence && names.contains `ArcTransfer do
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
  let targets := [`ArcColour.config_iff, `ArcColour.links_iff, `ArcColour.links_mono, `ArcColour.restrict_config, `ArcColour.clash_card, `ArcColour.extend_inj, `ArcColour.no_clash, `ArcColour.extend_config, `ArcColour.seeds_count, `ArcColour.growth, `ArcColour.reserve_colour, `ArcColour.finish, `ArcColour.board_rotate, `ArcColour.board_distinct, `ArcColour.board_finish, `ArcColour.choice_of_preparation, `ArcColour.uses_of_choice, `ArcColour.uses_all, `ArcColour.min_le, `ArcColour.gap_of_preparation, `ArcColour.diverges_of_preparation, `ArcColour.reflect, `ArcColour.envelope, `ArcColour.f_range, `ArcColour.hand_range, `ArcColour.translate, `ArcColour.product, `ArcColour.half1, `ArcColour.half2, `ArcColour.upper_J, `ArcColour.risk_margin, `ArcColour.saving, `ArcColour.diff7, `ArcColour.int7, `ArcColour.inner, `ArcColour.outer, `ArcColour.integral_margin, `ArcColour.low_is_lower, `ArcColour.zeta_floor, `ArcColour.H_bound, `ArcColour.tot_convolve, `ArcColour.tot_bound, `ArcColour.one_sided, `ArcColour.shifted_range, `ArcColour.average_range, `ArcColour.average_one_sided, `ArcColour.kernel_one_sided, `ArcColour.mesh_bound, `ArcColour.mesh_cap, `ArcColour.inner_mesh, `ArcColour.block_cap, `ArcColour.block_sum, `ArcColour.multiples_closed, `ArcColour.multiples_open, `ArcColour.share_sum, `ArcColour.tri_div, `ArcColour.exchange, `ArcColour.gap_to_blocks, `ArcColour.gap_cap, `ArcColour.sep, `ArcColour.sep_same, `ArcColour.choices_iff, `ArcColour.choices_count, `ArcColour.choices_real, `ArcColour.past_iff, `ArcColour.layer_iff, `ArcColour.past_shape, `ArcColour.past_gaps, `ArcColour.past_equation, `ArcColour.layer_card, `ArcColour.vertical_card, `ArcColour.point_range, `ArcColour.layer_mass, `ArcColour.mass_range, `ArcColour.layer_total, `ArcColour.risk_layers, `ArcColour.layer_range, `ArcColour.vertical_bound, `ArcColour.term_bound, `ArcColour.error_sum, `ArcColour.risk_cap, `ArcColour.twice, `ArcColour.point_turn, `ArcColour.average, `ArcColour.turn_eq, `ArcColour.turn_area, `ArcColour.turn_pair, `ArcColour.risk_reverse, `ArcColour.line_count, `ArcColour.line_bound, `ArcColour.before_strict, `ArcColour.back_strict, `ArcColour.cubic_profile, `ArcColour.cubic_duo, `ArcColour.preparation_of_transfer, `ArcColour.gap_of_transfer, `ArcColour.cum_diff, `ArcColour.charge_integral, `ArcColour.charged_exact, `ArcColour.count_margin, `ArcColour.mean_const, `ArcColour.mean_mono, `ArcColour.mean_add, `ArcColour.mean_sub, `ArcColour.mean_mul, `ArcColour.mean_mul_right, `ArcColour.mean_div, `ArcColour.mean_abs, `ArcColour.fair, `ArcColour.covariance, `ArcColour.short_identity, `ArcColour.long_identity, `ArcColour.jump_eq, `ArcColour.jump_zero, `ArcColour.jump_small, `ArcColour.centered, `ArcColour.pair_drift, `ArcColour.one_exp, `ArcColour.run_mono, `ArcColour.run_mul, `ArcColour.process_bound, `ArcColour.process_markov, `ArcColour.account_step, `ArcColour.tail, `ArcColour.capital_nonneg, `ArcColour.capital_bound, `ArcColour.ticket, `ArcColour.mean_sum, `ArcColour.run_sum, `ArcColour.output_count, `ArcColour.J_nonneg, `ArcColour.exact_coefficient, `ArcColour.gap_precise, `ArcColour.forward_precise, `ArcColour.backward_precise, `ArcColour.weighted_cost]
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
  IO.println "PASS kernel replay of the finite profiles, reserve colouring, finite probability estimates and conditional implications"
