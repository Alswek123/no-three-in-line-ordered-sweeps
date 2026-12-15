import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names : List Name := [`OddDegree,
    `OddSpace,
    `OddLines,
    `OddRank,
    `OddLower,
    `OddMinimal,
    `OddUpper,
    `OddPencil,
    `OddPole,
    `OddConcurrent,
    `OddCompatible,
    `OddCount,
    `OddCover,
    `OddReduction,
    `OddQuadratic,
    `OddSquare,
    `OddShape,
    `OddContradiction,
    `OddDirection,
    `OddAffine,
    `OddProjective,
    `OddFrame,
    `OddIncidence,
    `OddProjectiveLower,
    `OddParabola,
    `OddSharp,
    `OddDual,
    `OddSecants,
    `OddEquivalence,
    `OddSubspaces,
    `OddStandard]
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
  let targets : List Name := [`OddSecants.Data.lower,
    `OddSecants.Data.minimal_multiple,
    `OddSecants.Data.degree_bound,
    `OddSecants.Pencil.ordinary_D,
    `OddSecants.Pencil.sign,
    `OddSecants.Pencil.compatible,
    `OddSecants.Pencil.bound,
    `OddSecants.Pencil.odd_weight,
    `OddSecants.Pencil.reduce,
    `OddSecants.Pencil.triple_square,
    `OddSecants.Pencil.make_linear,
    `OddSecants.Pencil.contradiction,
    `OddSecants.Pencil.lower_bound,
    `OddSecants.Shift.lift_le,
    `OddSecants.affine_lower,
    `OddSecants.canonical,
    `OddSecants.inc_change,
    `OddSecants.projective_lower,
    `OddSecants.roots_parity,
    `OddSecants.example_exact,
    `OddSecants.odd_secants_minimum,
    `OddSecants.is_line_iff,
    `OddSecants.equation_unique,
    `OddSecants.duality,
    `OddSecants.coordinates,
    `OddSecants.BBFT11,
    `OddSecants.project_bij,
    `OddSecants.ker_description,
    `OddSecants.identify_line,
    `OddSecants.transport_fold,
    `OddSecants.BBFT11_projective]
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
  IO.println "PASS kernel replay of BBFT Conjecture 11, including sharpness"
