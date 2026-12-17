import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `AreaBase && names.contains `AreaThreshold && names.contains `AreaNormalized do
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
  let targets := [`CyclicTriples.Cap.bound, `CyclicTriples.Oval.Arc.conic, `CyclicTriples.separated_false, `CyclicTriples.Eight.bound, `LatticeAreas.prime, `LatticeAreas.large_pair, `LatticeAreas.descent, `LatticeAreas.eight, `LatticeAreas.square_collision, `LatticeAreas.odd_square, `LatticeAreas.three_product, `LatticeAreas.Seven.impossible, `LatticeAreas.two_product, `LatticeAreas.Remainder.four_bound, `LatticeAreas.Remainder.twelve, `LatticeAreas.Remainder.twenty, `LatticeAreas.composite, `LatticeAreas.alternatives, `LatticeAreas.capacity, `LatticeAreas.every_modulus, `LatticeAreas.extra_modulus, `LatticeAreas.all_sizes, `LatticeAreas.exceptional, `LatticeAreas.twelve_points, `LatticeAreas.odd_sharp, `LatticeAreas.upper, `LatticeAreas.sharp_cases, `LatticeAreas.classification, `LatticeAreas.edge_iff, `LatticeAreas.normalize, `LatticeAreas.normalized, `LatticeAreas.scaled_iff, `LatticeAreas.common_iff, `LatticeAreas.checkerboard_iff, `LatticeAreas.every_area]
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
  IO.println "PASS kernel replay of the lattice triangle area theorems"
