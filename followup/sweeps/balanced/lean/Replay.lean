import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `BalanceTrial && names.contains `BalanceLaw && names.contains `BalanceRestore do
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
  let targets := [`Balance.multiplier, `Balance.cov_step, `Balance.product_law, `Balance.pair_discount, `Balance.paid_trial, `Balance.choose_branch, `Balance.tilted_coin, `Balance.rounded_restore, `Balance.short_update, `Balance.long_update, `Balance.short_safe, `Balance.long_safe, `Balance.short_factor, `Balance.linear_budget, `Balance.floor_mark, `Balance.triple_trigger, `Balance.triple_mono, `Balance.divisor_line, `Balance.divisor_spacing, `Balance.shell, `Balance.new_trial, `Balance.remove_one, `Balance.weighted_pass, `Balance.clip_mix, `Balance.large_prefix, `Balance.small_prefix, `Balance.tail_identity, `Balance.sorted_price, `Balance.center_step, `Balance.center_terminal, `Balance.center_start, `Balance.cross_identity, `Balance.square_cover, `Balance.square_trigger, `Balance.lost, `Balance.high_cover, `Balance.row_error, `Balance.change_injective, `Balance.positive_solution, `Balance.corner_mass, `Balance.exact_mix, `Balance.residual_energy, `Balance.greedy, `Balance.priced_average, `Balance.mix_total, `Balance.law_of_prices, `Balance.ind_total, `Balance.row_total, `Balance.mass_apply, `Balance.row_law, `Balance.balanced_of_prices, `Balance.law_mix, `Balance.restore, `Balance.count_law, `Balance.Example.coordinates, `Balance.Example.injective, `Balance.Example.norm, `Balance.Example.rows, `Balance.Example.marginals, `Balance.Example.count_five, `Balance.Example.target_sum, `Balance.Example.last_site, `Balance.Example.exact_example]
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
  IO.println "PASS kernel replay of the balanced rounding lemmas"
