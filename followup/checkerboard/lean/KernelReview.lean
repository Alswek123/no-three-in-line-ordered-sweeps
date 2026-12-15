import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `Prellberg && names.contains `Problem do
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
  let targets := [`Prellberg.conjecture_one, `Prellberg.uniform_bound, `Prellberg.refined_upper,
    `Prellberg.Conic.no_three, `Prellberg.Conic.count, `Prellberg.Conic.monochrome,
    `Prellberg.integer_upper, `Prellberg.infinitely_many_boards, `Prellberg.Board22.bounds,
    `Prellberg.Board23.odd_lower, `Prellberg.Board23.bounds,
    `Prellberg.denominator_bound, `Prellberg.gap_numerical, `Prellberg.gap_four,
    `Prellberg.integer_gap, `Prellberg.five,
    `Prellberg.Board40.four, `Prellberg.Board40.bound,
    `Prellberg.Board40.value, `Prellberg.Board40.strict_floor,
    `Prellberg.More.lower24even, `Prellberg.More.lower25odd, `Prellberg.More.lower28even,
    `Prellberg.Four.exact22even, `Prellberg.Four.exact23even, `Prellberg.Four.exact23odd, `Prellberg.Four.exact28even, `Prellberg.Four.exact33odd, `Prellberg.Four.exact40even,
    `Prellberg.periodic_cut,
    `Prellberg.bounded_gaps_four, `Prellberg.bounded_gaps, `Prellberg.board1907,
    `Rectangle.doubled,
    `Rectangle.rectangle_gap,
    `Rectangle.two_axes,
    `Rectangle.Setup.queens, `Rectangle.Queens.bound,
    `Rectangle.Setup.estimate,
    `Rectangle.modular_four, `Rectangle.modular_gap, `Rectangle.modular_excess]
  for m in `Prellberg.conjectureOne :: targets do
    if env.contains m then throw <| IO.userError s!"already present {m}"
  IO.println s!"Local modules {names.length}, kernel declarations {additions.size}, unsafe/partial compiler auxiliaries skipped {skipped}"
  let checked ← Lean.Environment.replay additions env
  let some (.thmInfo info) := checked.find? `Prellberg.conjecture_one
    | throw <| IO.userError "missing checked theorem"
  unless info.type.isConstOf `Prellberg.conjectureOne do
    throw <| IO.userError "target statement mismatch"
  let ctx : Core.Context := {fileName := "",fileMap := .ofString ""}
  for name in targets do
    unless checked.contains name do throw <| IO.userError s!"missing {name}"
    let (ax,_) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO ctx {env := checked}
    unless ax.size == 3 && ax.contains `propext && ax.contains `Classical.choice && ax.contains `Quot.sound do
      throw <| IO.userError s!"unexpected axiom set {ax}"
    IO.println s!"Replayed {name}, axioms {ax}"
  IO.println "PASS kernel replay of the three limits, integer gap, denominator, bounded gaps and board bounds, rectangle and modular gaps"
