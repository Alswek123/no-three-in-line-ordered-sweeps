import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `GridProblem && names.contains `ShuffleProblem && names.contains `PoolMain do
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
  let targets := [`Reveal.Grid.allowed, `Reveal.Grid.weights, `Reveal.Grid.volume, `Reveal.Atlas.Weights.gain, `Reveal.Family.all_entropy, `Reveal.Shuffle.pool_entropy, `Reveal.Shuffle.pool_light, `Reveal.Shuffle.avg_pool, `Reveal.Shuffle.for_pool, `Reveal.Shuffle.drop_twice, `Reveal.Shuffle.two_drops, `Reveal.Shuffle.step_cost, `Reveal.Shuffle.cubic_cost, `Reveal.Shuffle.iterated_one, `Reveal.Shuffle.ratio, `Reveal.Shuffle.full_cost, `Reveal.Shuffle.log_tail, `Reveal.Shuffle.family_tail, `Reveal.Shuffle.completions, `Reveal.Shuffle.cover_plot, `Reveal.Shuffle.winner_count, `Reveal.Shuffle.falling_cost, `Reveal.Shuffle.restriction, `Reveal.Shuffle.random_permutation, `Reveal.Shuffle.pool_size, `Reveal.Shuffle.fit_count, `Reveal.Shuffle.eligible, `Reveal.Shuffle.slot_count, `Reveal.Shuffle.two_slots, `Reveal.Shuffle.control, `Reveal.Shuffle.one_slot, `Reveal.Shuffle.random_rows, `Reveal.Shuffle.fee_dual, `Reveal.Shuffle.dropped, `Reveal.Shuffle.inflated, `Reveal.Shuffle.pair_scalar, `Reveal.Shuffle.transfer, `Reveal.Shuffle.gram_formula, `Reveal.Shuffle.expand_square, `Reveal.Shuffle.predictive_square, `Reveal.Shuffle.remove_diagonal, `Reveal.Shuffle.thin, `Reveal.Shuffle.exclusive_identity, `Reveal.Shuffle.solo, `Reveal.Shuffle.shared, `Reveal.Shuffle.overlap_line, `Reveal.Shuffle.quadratic_loss, `Reveal.Shuffle.overlap_rms, `Reveal.Shuffle.overlap_family, `Reveal.Shuffle.double_formula, `Reveal.Shuffle.repeated_witness]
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
  IO.println "PASS kernel replay of the permutation and row bounds and finite overlap lemmas"
