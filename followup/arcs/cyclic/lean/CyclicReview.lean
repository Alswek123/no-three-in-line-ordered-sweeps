import Lean
import Lean.Replay

/-! This auditor is separate from the proof. A fresh kernel environment
contains only library imports. Replay the provided local modules in order. -/
open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names == (("CyclicProblem CyclicBase CyclicArc CyclicMoments CyclicIsolation CyclicPair CyclicCap CyclicSlope CyclicQuadratic CyclicDown CyclicCRT CyclicSquare CyclicPrime CyclicVanish CyclicTangents CyclicOval CyclicConic CyclicPencil CyclicSmallPrime CyclicReduction CyclicPositive CyclicEightLocal CyclicEight CyclicEightBound CyclicTwentyFour CyclicEightGraph CyclicSixteen CyclicNineTen CyclicCross CyclicChart CyclicCluster CyclicFourRows CyclicSeven CyclicPaint CyclicTriple CyclicFive CyclicFinal".splitOn " ").map String.toName) do
    throw <| IO.userError "missing modules or wrong order"
  let mut libs : Array Import := #[]
  let mut seen : Array Name := #[]
  for m in names do
    let path := System.FilePath.mk (toString m ++ ".olean")
    let (data, _) ← readModuleData path
    if seen.contains m then throw <| IO.userError s!"repeated module {m}"
    for i in data.imports do
      unless seen.contains i.module do
        unless i.module == `Init || i.module == `Std || (`Mathlib).isPrefixOf i.module do
          throw <| IO.userError s!"unverified dependency {i.module}"
        unless libs.any (fun x => x.module == i.module) do libs := libs.push i
    seen := seen.push m
  let mut env ← importModules libs {} (trustLevel := 0)
  seen := #[]
  let mut checked := 0
  let mut skipped := 0
  for m in names do
    let path := System.FilePath.mk (toString m ++ ".olean")
    let (data, _) ← readModuleData path
    if seen.contains m then throw <| IO.userError s!"repeated module {m}"
    for i in data.imports do
      unless seen.contains i.module || libs.any (fun x => x.module == i.module) do
        throw <| IO.userError s!"unverified dependency {i.module}"
    seen := seen.push m
    let mut add : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        skipped := skipped + 1
      else
        match c with
        | .axiomInfo _ => throw <| IO.userError s!"unexpected local axiom {c.name}"
        | _ => add := add.insert c.name c
    env ← Lean.Environment.replay add env
    checked := checked + add.size
    IO.println s!"Replayed {m} ({add.size} declarations)"
    (← IO.getStdout).flush
  IO.println s!"Local modules {names.length}, kernel declarations {checked}, unsafe/partial compiler auxiliaries skipped {skipped}"
  let targets := [`CyclicTriples.core_free, `CyclicTriples.classification, `CyclicTriples.graphs]
  for (n,t) in [(`CyclicTriples.classification,`CyclicTriples.Classification),
                (`CyclicTriples.core_free,`CyclicTriples.CoreFree)] do
    let some (.thmInfo info) := env.find? n
      | throw <| IO.userError s!"missing {n}"
    unless info.type.isConstOf t do
      throw <| IO.userError s!"wrong target {n}"
  let ctx : Core.Context := {fileName := "",fileMap := .ofString ""}
  for n in targets do
    unless env.contains n do throw <| IO.userError s!"missing {n}"
    let (ax,_) ← (Lean.collectAxioms n : CoreM (Array Name)).toIO ctx {env := env}
    for a in ax do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throw <| IO.userError s!"unexpected axiom {a}"
    IO.println s!"Checked {n}, axioms {ax}"
  IO.println "PASS kernel replay of the cyclic classification"
