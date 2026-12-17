import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `SplitClass && names.contains `SplitShape && names.contains `SplitSpace do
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
  let targets := [`Reveal.Layers.same_mixed, `Reveal.Layers.tag_mixed, `Reveal.Layers.same_odd, `Reveal.Layers.signs, `Reveal.Layers.tails, `Reveal.Layers.family_share, `Reveal.Layers.test_half, `Reveal.Layers.test_strip, `Reveal.Layers.signed_squares, `Reveal.Layers.mixed_rate, `Reveal.Layers.all_rate, `Reveal.Layers.risk_slack, `Reveal.Layers.savings, `Reveal.Layers.middle_only, `Reveal.Layers.width_extra, `Reveal.Layers.edge_relax, `Reveal.Layers.edge_bound, `Reveal.Layers.trapezoid, `Reveal.Layers.prefix_sub, `Reveal.Layers.certified_order, `Reveal.Layers.distinct_tags, `Reveal.Layers.integer_cover, `Reveal.Layers.signed_width, `Reveal.Layers.unique_reduced, `Reveal.Layers.ordered_gap, `Reveal.Layers.cell_mono, `Reveal.Layers.cell_unique, `Reveal.Layers.strip_card, `Reveal.Layers.sum_cover, `Reveal.Layers.mul_cover, `Reveal.Layers.list_card, `Reveal.Layers.words_count, `Reveal.Layers.lift_cost, `Reveal.Layers.at_height, `Reveal.Layers.to_band, `Reveal.Layers.at_point, `Reveal.Layers.anchor_rule, `Reveal.Layers.read_back, `Reveal.Layers.short_mem, `Reveal.Layers.lies, `Reveal.Layers.zone_card, `Reveal.Layers.zone_mem, `Reveal.Layers.all_src, `Reveal.Layers.joins_size, `Reveal.Layers.joins_mem, `Reveal.Layers.joins_card, `Reveal.Layers.cut_card, `Reveal.Layers.hit_cut, `Reveal.Layers.remove_sub, `Reveal.Layers.remove_cost, `Reveal.Layers.remove_avoids, `Reveal.Layers.retained_sub, `Reveal.Layers.retained_good, `Reveal.Layers.dichotomy, `Reveal.Layers.hit_mean, `Reveal.Layers.mean_rule, `Reveal.Layers.mean_bound, `Reveal.Layers.price_bound, `Reveal.Layers.exists_great, `Reveal.Layers.finite_avoidance, `Reveal.Layers.two_ok, `Reveal.Layers.two_avoid, `Reveal.Layers.no_hit, `Reveal.Layers.spacing, `Reveal.Layers.finite_spacing]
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
  IO.println "PASS kernel replay of the finite parity and spacing statements"
