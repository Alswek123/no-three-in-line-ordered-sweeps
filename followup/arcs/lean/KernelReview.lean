import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `ArcMain && names.contains `ArcProblem do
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
  let targets := [`ArcLift.tangent_bound, `ArcLift.long_injective, `ArcLift.long_window,
    `ArcLift.eight_fifths,
    `ArcLift.Repeated.short_axis,
    `ArcLift.Repeated.axis,
    `ArcLift.Repeated.even_block,
    `ArcLift.Repeated.odd_block,
    `ArcLift.Repeated.short_pair,
    `ArcLift.Repeated.long_pair,
    `ArcLift.Repeated.single,
    `ArcLift.Repeated.small_two,
    `ArcLift.Repeated.middle_two,
    `ArcLift.Repeated.upper_two,
    `ArcLift.Repeated.single_moment,
    `ArcLift.Repeated.axis_bound,
    `ArcLift.Repeated.DoubleSquare.energy,
    `ArcLift.Repeated.DoubleSquare.basic,
    `ArcLift.Repeated.DoubleSquare.extra,
    `ArcLift.Repeated.DoubleSquare.basic_linear,
    `ArcLift.Repeated.DoubleSquare.extra_linear,
    `ArcLift.Repeated.small_one,
    `ArcLift.Repeated.large_one]
  for m in `ArcLift.eightFifths :: targets do
    if env.contains m then throw <| IO.userError s!"already present {m}"
  IO.println s!"Local modules {names.length}, kernel declarations {additions.size}, unsafe/partial compiler auxiliaries skipped {skipped}"
  let checked ← Lean.Environment.replay additions env
  let some (.thmInfo info) := checked.find? `ArcLift.eight_fifths
    | throw <| IO.userError "missing checked theorem"
  unless info.type.isConstOf `ArcLift.eightFifths do
    throw <| IO.userError "target statement mismatch"
  let ctx : Core.Context := {fileName := "",fileMap := .ofString ""}
  for name in targets do
    unless checked.contains name do throw <| IO.userError s!"missing {name}"
    let (ax,_) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO ctx {env := checked}
    unless ax.all (fun a => #[`propext, `Classical.choice, `Quot.sound].contains a) do
      throw <| IO.userError s!"unexpected axiom set {ax}"
    IO.println s!"Replayed {name}, axioms {ax}"
  IO.println "PASS kernel replay of the tangent and long-window theorems and the repeated-diagonal lemmas"
