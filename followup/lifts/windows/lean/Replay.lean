import Lean
import Lean.Replay

/-! Optional audit executable. This file is not imported by the proof.
Rebuild a base environment from the library imports only, then send the
local proof terms through Lean's kernel replay implementation. -/

open Lean

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let names := args.map String.toName
  unless names.contains `WinParity && names.contains `WinTransfer && names.contains `WinLift do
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
  let targets := [`Reveal.Bundles.delta_le, `Reveal.Bundles.delta_single_add, `Reveal.Bundles.delta_single_erase, `Reveal.Bundles.bd_empty, `Reveal.Bundles.bd_single, `Reveal.Bundles.bd_insert, `Reveal.Bundles.bd_step, `Reveal.Bundles.bd_delta, `Reveal.Bundles.sign_step, `Reveal.Bundles.sign_delta, `Reveal.Bundles.delta_card, `Reveal.Bundles.size_boundary, `Reveal.Bundles.expanding, `Reveal.Bundles.short_of_small, `Reveal.Bundles.short_unique, `Reveal.Bundles.repr, `Reveal.Bundles.norm, `Reveal.Bundles.edge, `Reveal.Bundles.from_ne, `Reveal.Bundles.centered, `Reveal.Bundles.compose, `Reveal.Bundles.shift, `Reveal.Bundles.block, `Reveal.Bundles.sum_divR, `Reveal.Bundles.block_psd, `Reveal.Bundles.psd, `Reveal.Bundles.init, `Reveal.Bundles.form_add, `Reveal.Bundles.form_smul, `Reveal.Bundles.OK.lower, `Reveal.Bundles.OK.add, `Reveal.Bundles.OK.scale, `Reveal.Bundles.OK.eq_on, `Reveal.Bundles.OK.mass, `Reveal.Bundles.hit_product, `Reveal.Bundles.OK.tick, `Reveal.Bundles.hit_complement, `Reveal.Bundles.OK.relation, `Reveal.Bundles.OK.pair, `Reveal.Bundles.OK.identities, `Reveal.Bundles.OK.capacity, `Reveal.Bundles.cramer_linear, `Reveal.Bundles.exchange, `Reveal.Bundles.compare_volume, `Reveal.Bundles.bounded_volume, `Reveal.Bundles.volume_gap, `Reveal.Bundles.pay_range, `Reveal.Bundles.factor_pos, `Reveal.Bundles.score_upper, `Reveal.Bundles.score_start, `Reveal.Bundles.factor_update, `Reveal.Bundles.pivot, `Reveal.Bundles.discard_mass, `Reveal.Bundles.allowed_insert, `Reveal.Bundles.prune_or, `Reveal.Bundles.prune, `Reveal.Bundles.Stable.control, `Reveal.Bundles.protected_sum, `Reveal.Bundles.Stable.protect, `Reveal.Bundles.Safe.weaken, `Reveal.Bundles.Safe.add, `Reveal.Bundles.Safe.scale, `Reveal.Bundles.Safe.comp, `Reveal.Bundles.Safe.id, `Reveal.Bundles.Safe.zero, `Reveal.Bundles.Safe.sum, `Reveal.Bundles.Safe.ind, `Reveal.Bundles.Safe.clause, `Reveal.Bundles.word_safe, `Reveal.Bundles.lower_product, `Reveal.Bundles.absolute_product, `Reveal.Bundles.word_psd, `Reveal.Bundles.Safe.nonnegTerm, `Reveal.Bundles.min_cube, `Reveal.Bundles.safe_affine, `Reveal.Bundles.safe_shift, `Reveal.Bundles.safe_bounds, `Reveal.Bundles.baseOK, `Reveal.Bundles.transfer, `Reveal.Bundles.match_other, `Reveal.Bundles.match_lifts, `Reveal.Bundles.near_product, `Reveal.Bundles.near_sum, `Reveal.Bundles.abs_prod_le, `Reveal.Bundles.near_mid, `Reveal.Bundles.near_end, `Reveal.Bundles.zero_if_near, `Reveal.Bundles.rotation_rigidity, `Reveal.Bundles.same_ratio, `Reveal.Bundles.one_edge, `Reveal.Bundles.total, `Reveal.Bundles.cover, `Reveal.Bundles.cheap, `Reveal.Bundles.private_star, `Reveal.Bundles.reduce_family, `Reveal.Bundles.line_square, `Reveal.Bundles.signed_pairs, `Reveal.Bundles.pair_bound, `Reveal.Bundles.covariance_bound, `Reveal.Bundles.dense_count, `Reveal.Bundles.deletion_density, `Reveal.Bundles.log_margin, `Reveal.Bundles.fractional_cut, `Reveal.Bundles.scalar_score, `Reveal.Bundles.restore_score, `Reveal.Bundles.exact_mass]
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
  IO.println "PASS kernel replay of the finite parity, volume and geometry statements"
