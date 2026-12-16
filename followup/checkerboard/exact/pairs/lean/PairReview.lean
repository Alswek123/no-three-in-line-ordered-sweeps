import Lean
import Lean.Replay

/-! This auditor is separate from the proof. A fresh kernel environment
contains only library imports. Replay the provided local modules in order. -/
open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  let full := names.contains `PairFinal
  unless names.contains `PairTheorem && names.contains `PairedCorner do
    throw <| IO.userError "missing analytic modules"
  if full && !(names.contains `PairData) then
    throw <| IO.userError "missing finite cover"
  let mut libs : Array Import := #[]
  let mut seen : Array Name := #[]
  -- Data and the closing theorem have local imports only. All actual imports
  -- are checked in the replay loop, including those of the data modules.
  for m in names.takeWhile (· != `PairData01) do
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
  let targets := [`Paired.necessary, `Paired.corner, `PairTest.feasible, `PairTest.actual,
    `PairTest.classification_of_cover] ++
    if full then [`PairTest.coverage, `PairTest.two_intervals] else []
  if full then
    let some (.thmInfo info) := env.find? `PairTest.two_intervals
      | throw <| IO.userError "missing two_intervals"
    unless info.type.isConstOf `PairTest.Classification do
      throw <| IO.userError "wrong classification statement"
    let some (.thmInfo cv) := env.find? `PairTest.coverage
      | throw <| IO.userError "missing coverage"
    unless cv.type.isConstOf `PairTest.Coverage do
      throw <| IO.userError "wrong coverage statement"
  let ctx : Core.Context := {fileName := "",fileMap := .ofString ""}
  for n in targets do
    unless env.contains n do throw <| IO.userError s!"missing {n}"
    let (ax,_) ← (Lean.collectAxioms n : CoreM (Array Name)).toIO ctx {env := env}
    for a in ax do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throw <| IO.userError s!"unexpected axiom {a}"
    IO.println s!"Checked {n}, axioms {ax}"
  if full then IO.println "PASS full kernel replay of the two-interval theorem"
  else IO.println "PASS partial replay only (no unconditional classification)"
