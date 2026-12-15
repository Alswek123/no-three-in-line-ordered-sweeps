import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names : List Name := [`ArcContact, `ArcValuations, `ArcGridPrice]
  unless args.isEmpty do throw <| IO.userError "no arguments expected"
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
  let targets : List Name := [`PrimeArc.hessian_chart,
    `PrimeArc.polar_derivative,
    `PrimeArc.restriction_jet,
    `PrimeArc.quotient_jet,
    `PrimeArc.polar_along,
    `PrimeArc.double_contact,
    `PrimeArc.branch_relation,
    `PrimeArc.cusp,
    `PrimeArc.local_estimate,
    `PrimeArc.combine,
    `PrimeArc.no_high_degree,
    `PrimeArc.threshold,
    `PrimeArc.Grid.above,
    `PrimeArc.Grid.one_big,
    `PrimeArc.Grid.one_repeat,
    `PrimeArc.Grid.one_moment,
    `PrimeArc.Grid.one_injective,
    `PrimeArc.Grid.price_bound,
    `PrimeArc.Grid.single,
    `PrimeArc.Grid.pair,
    `PrimeArc.Grid.two_injective,
    `PrimeArc.Grid.two_big,
    `PrimeArc.Grid.two_small,
    `PrimeArc.Grid.rectangle_identity,
    `PrimeArc.Grid.square_identity,
    `PrimeArc.Grid.long_count]
  for m in targets do
    if env.contains m then throw <| IO.userError s!"already present {m}"
  IO.println s!"Local modules {names.length}, kernel declarations {additions.size}, unsafe/partial compiler auxiliaries skipped {skipped}"
  let checked ← Lean.Environment.replay additions env
  let ctx : Core.Context := {fileName := "",fileMap := .ofString ""}
  for name in targets do
    unless checked.contains name do throw <| IO.userError s!"missing {name}"
    let (ax,_) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO ctx {env := checked}
    unless ax.all (fun a => #[`propext, `Classical.choice, `Quot.sound].contains a) do
      throw <| IO.userError s!"unexpected axiom set {ax}"
    IO.println s!"Replayed {name}, axioms {ax}"
  IO.println "PASS kernel replay of contact algebra, numerical branch implications and grid prices"
