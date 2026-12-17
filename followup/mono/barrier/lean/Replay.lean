import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `DiamondClip && names.contains `DiamondSum && names.contains `DiamondEmpty do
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
  let targets := [`Reveal.Diamond.clip_range, `Reveal.Diamond.clip_square, `Reveal.Diamond.clip_linear, `Reveal.Diamond.clip_cube, `Reveal.Diamond.clip_tangent, `Reveal.Diamond.optimal_scale, `Reveal.Diamond.order_cube, `Reveal.Diamond.clipped_total, `Reveal.Diamond.unclipped_total, `Reveal.Diamond.marginal, `Reveal.Diamond.split_missing, `Reveal.Diamond.pi_upper, `Reveal.Diamond.weaken, `Reveal.Diamond.arbitrary, `Reveal.Diamond.pbonus, `Reveal.Diamond.full, `Reveal.Diamond.half, `Reveal.Diamond.dm5, `Reveal.Diamond.dm0, `Reveal.Diamond.dm1, `Reveal.Diamond.dm2, `Reveal.Diamond.dm3, `Reveal.Diamond.dm4, `Reveal.Diamond.short_support, `Reveal.Diamond.residue_group, `Reveal.Diamond.unit_error, `Reveal.Diamond.Depend.Model.remove, `Reveal.Diamond.Depend.Model.compare_hit, `Reveal.Diamond.Depend.Model.upper, `Reveal.Diamond.Depend.Model.finite_tail, `Reveal.Diamond.Depend.Model.tail_fraction, `Reveal.Diamond.Depend.Model.short_removal, `Reveal.Diamond.Depend.Model.lower]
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
  IO.println "PASS kernel replay of the finite line, probability and numerical inequalities"
