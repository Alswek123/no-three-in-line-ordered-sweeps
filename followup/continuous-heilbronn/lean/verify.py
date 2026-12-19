"""Offline clean build with Lean 4.19.0 and secondary replay in the kernel."""
from pathlib import Path
import os, re, shutil, subprocess, tempfile
ROOT = Path(__file__).resolve().parent
# Prefer an explicit Mathlib v4.19.0 environment, as supplied by lake env.
BOOT = (ROOT / "../../../../../../lean4").resolve()
local = BOOT / "lean-4.19.0-windows/bin/lean.exe"
LEAN = os.environ.get("HEAL_LEAN") or (str(local) if local.is_file() else shutil.which("lean"))
if not LEAN:
    raise SystemExit("Set HEAL_LEAN to the path of the Lean 4.19.0 executable")
if os.environ.get("LEAN_PATH"):
    DEPS = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)
            if p and Path(p).resolve() not in (ROOT,ROOT.parent)]
elif local.is_file():
    math = BOOT / "mathsrc/.lake"
    lib = math / "build/lib/lean"
    cache = ROOT.parent.parent / "work/lib"
    if (cache/"Mathlib/NumberTheory/Bertrand.olean").is_file():
        lib = cache
    DEPS = [lib, *(math / "packages").glob("*/.lake/build/lib/lean")]
else:
    raise SystemExit("Use lake env python /path/to/verify.py in a built Mathlib project")
FINAL = "SplitProof"

def verify(tmp):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str,[tmp,*DEPS])))
    def run(*args):
        r = subprocess.run([LEAN,"-j","1","-s","16384","-DElab.async=false",*args],cwd=tmp,env=env,
                           creationflags=getattr(subprocess,"BELOW_NORMAL_PRIORITY_CLASS",0),
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
        if r.stdout: print(r.stdout,end="",flush=True)
        r.check_returncode()
        if any(x in r.stdout for x in ("sorryAx","warning:","error:","PANIC")):
            raise RuntimeError("Unclean output")
        return r.stdout
    if "version 4.19.0" not in run("--version"): raise RuntimeError("Wrong Lean version")
    mods = {}
    def visit(m):
        if m in mods or m.startswith("Mathlib."): return
        if not m.isidentifier(): raise ValueError(m)
        src = (ROOT/(m+".lean")).read_bytes()
        txt = src.decode("utf-8-sig")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac|implemented_by|opaque)\b",txt):
            raise ValueError("Forbidden token in "+m)
        deps = re.findall(r"^import\s+(\S+)",txt,re.M)
        for d in deps: visit(d)
        mods[m] = [d for d in deps if d in mods]
        (tmp/(m+".lean")).write_bytes(src)
    visit(FINAL)
    for m in mods:
        run("-o",m+".olean",m+".lean")
        print("Compiled",m,flush=True)
    for m in mods:
        name = m+".lean"
        if (ROOT/name).read_bytes() != (tmp/name).read_bytes(): raise RuntimeError("Source changed: "+name)
    shutil.copyfile(ROOT/"Audit.lean",tmp/"Audit.lean")
    shutil.copyfile(ROOT/"Replay.lean",tmp/"Replay.lean")
    out = run("Audit.lean")
    targets = ('Heal.Split.five', 'Heal.Split.sign', 'Heal.Split.first_expansion', 'Heal.Split.second_expansion', 'Heal.Split.four_wedges', 'Heal.Split.normalized', 'Heal.Split.score_zero', 'Heal.Split.score_iff', 'Heal.Split.alphabet_exists', 'Heal.Split.ratio_sep', 'Heal.Split.pieces', 'Heal.Split.Params.unique_signed', 'Heal.Split.Params.combine', 'Heal.Split.det_apply3', 'Heal.Split.Params.J_size', 'Heal.Split.Params.source_exists', 'Heal.Split.Params.window_score', 'Heal.Split.Params.window_iff', 'Heal.Split.Prim.eq_of_parallel', 'Heal.Split.Params.recover', 'Heal.Split.Params.admissible_pair', 'Heal.Split.Params.column_recovery', 'Heal.Split.Params.injective', 'Heal.Split.Params.card_sources', 'Heal.Split.choose_params', 'Heal.Split.schedule_exists', 'Heal.Split.code_exists', 'Heal.Split.large_prime', 'Heal.Split.Params.Realizes.rank_r', 'Heal.Split.Params.Realizes.rank_p', 'Heal.Split.Params.mass_le', 'Heal.Split.equation10', 'Heal.Split.construction', 'Heal.Split.equal_square', 'Heal.Split.Params.Orbit.determinant', 'Heal.Split.Params.actual', 'Heal.Split.Params.necessary', 'Heal.Split.Edit.saving', 'Heal.Split.Params.direction', 'Heal.Split.Params.change_sum', 'Heal.Split.Params.force_digit', 'Heal.Split.Params.gain', 'Heal.Split.Uniform.volume', 'Heal.Split.Uniform.modulus', 'Heal.Split.uniform_rank', 'Heal.Split.width_bounds', 'Heal.Split.uniform_construction', 'Heal.Split.constant_rank', 'Heal.Split.fraction', 'Heal.Split.Params.safe_admissible', 'Heal.Split.Params.density', 'Heal.Split.Uniform.density', 'Heal.Split.Schedule.density', 'Heal.Split.log_rank', 'Heal.Split.special_iff', 'Heal.Split.two_label', 'Heal.Split.Shell.no_relation', 'Heal.Split.Shell.dimension', 'Heal.Split.Shell.compatibility', 'Heal.Split.Shell.lemma6', 'Heal.Split.Action.same_count', 'Heal.Split.Action.probability', 'Heal.Split.Action.unique_score', 'Heal.Split.Action.equation17', 'Heal.Split.Action.orbit_iff', 'Heal.Split.Action.source_law', 'Heal.Split.Action.restrict_orbit', 'Heal.Split.Action.send_pair', 'Heal.Split.Action.send_single', 'Heal.Split.Action.local_bound', 'Heal.Split.Action.glue_orbit', 'Heal.Split.Action.source_bound', 'Heal.Split.Action.in_lattice', 'Heal.Split.Action.lattice_rows', 'Heal.Split.Action.lattice_index', 'Heal.Split.Action.equation18', 'Heal.Split.Project.point_inj', 'Heal.Split.Project.projected', 'Heal.Split.Project.lower', 'Heal.Split.Project.cube_bound', 'Heal.Split.Project.window_lower', 'Heal.Split.Project.population', 'Heal.Split.Project.log_powers', 'Heal.Split.Project.projected_scale', 'Heal.Split.Count.plane', 'Heal.Split.Count.affine', 'Heal.Split.Count.cross_fiber', 'Heal.Split.Count.normals', 'Heal.Split.Count.ambient', 'Heal.Split.Count.fixed', 'Heal.Split.Count.fixed_c', 'Heal.Split.Count.fixed_v', 'Heal.Split.Count.fixed_g', 'Heal.Split.Count.det_count', 'Heal.Split.Count.mem_matrices', 'Heal.Split.Count.proposition7', 'Heal.Split.Count.minima', 'Heal.Split.Count.Minima.spacing', 'Heal.Split.Count.Minima.coset', 'Heal.Split.Count.Minima.product', 'Heal.Split.Count.regular', 'Heal.Split.Count.integral', 'Heal.Split.Count.change_inj', 'Heal.Split.Count.change_det', 'Heal.Split.Count.change_bound', 'Heal.Split.Count.sigma_mul', 'Heal.Split.Count.lattice_count', 'Heal.Split.Count.nonzero_branch', 'Heal.Split.Count.area_separation', 'Heal.Split.Count.plane_count', 'Heal.Split.Count.kernel_vector', 'Heal.Split.Count.support', 'Heal.Split.Count.equation21', 'Heal.Split.Count.singular_count', 'Heal.Split.Count.singular_plain', 'Heal.Split.Count.cut_columns', 'Heal.Split.Count.exceptional', 'Heal.Split.Count.equation22_count', 'Heal.Split.Count.nonzero_normalized', 'Heal.Split.Count.three_same', 'Heal.Split.Count.exceptional_large', 'Heal.Split.Count.equal_count', 'Heal.Split.Count.window_size', 'Heal.Split.Count.at_scale', 'Heal.Split.Select.paint_count', 'Heal.Split.Select.avoid', 'Heal.Split.Select.deletion', 'Heal.Split.Select.prune', 'Heal.Split.Select.extract', 'Heal.Split.Select.outcome', 'Heal.Split.Select.moments', 'Heal.Split.Select.scale_upper', 'Heal.Split.Select.exponent', 'Heal.Split.Select.n_power', 'Heal.Split.Select.interval_pop', 'Heal.Split.Select.constants', 'Heal.Split.Select.matched', 'Heal.Split.Select.from_moments', 'Heal.Split.Sample.direction', 'Heal.Split.Sample.reject_bound', 'Heal.Split.Sample.solo', 'Heal.Split.Sample.width_control', 'Heal.Split.Sample.eligible_count', 'Heal.Split.Sample.cap_mean', 'Heal.Split.Sample.first_moment', 'Heal.Split.Sample.three_law', 'Heal.Split.Sample.triple_total', 'Heal.Split.Sample.to_moments', 'Heal.Split.Sample.from_budget', 'Heal.Split.Progression.harmonic_bounds', 'Heal.Split.Progression.twist_total', 'Heal.Split.Progression.total_tail', 'Heal.Split.Progression.decompose', 'Heal.Split.Progression.approximate', 'Heal.Split.Progression.pair_estimate', 'Heal.Split.Progression.prime_gap', 'Heal.Split.Progression.interval', 'Heal.Split.Progression.from_means', 'Heal.Split.Progression.from_finite', 'Heal.Split.Sample.equation14', 'Heal.Split.Sample.price_last', 'Heal.Split.Sample.digit_saving', 'Heal.Split.Sample.nonsquare', 'Heal.Split.Sample.graph_free', 'Heal.Split.Sample.cover_pair', 'Heal.Split.Sample.cover_distinct', 'Heal.Split.Sample.W_distinct', 'Heal.Split.Sample.W_two', 'Heal.Split.Sample.W_any', 'Heal.Split.Sample.mod_distinct', 'Heal.Split.Sample.L_small', 'Heal.Split.Sample.second_prime', 'Heal.Split.Sample.ready', 'Heal.Split.Sample.Scheme.moments16', 'Heal.Split.Sample.Scheme.normalized', 'Heal.Split.Sample.Scheme.live_count', 'Heal.Split.Sample.Scheme.rate_bound', 'Heal.Split.Sample.Scheme.nonzero_cost', 'Heal.Split.Sample.Scheme.split_bound', 'Heal.Split.Sample.Scheme.scale_cast', 'Heal.Split.Sample.Scheme.transfer', 'Heal.Split.Sample.from_estimates', 'Heal.Split.DivMean.tau_bound', 'Heal.Split.DivMean.divisor_tail', 'Heal.Split.DivMean.mixed_count', 'Heal.Split.DivMean.tau_square', 'Heal.Split.DivMean.mixed_mean', 'Heal.Split.DivMean.linear', 'Heal.Split.DivMean.diff', 'Heal.Split.DivMean.site_mean', 'Heal.Split.DivMean.sigma_cost', 'Heal.Split.DivMean.by_labels', 'Heal.Split.DivMean.divisor_estimate', 'Heal.Split.DivMean.first_contribution', 'Heal.Split.DivMean.from_singular', 'Heal.Split.DivMean.origin_mean', 'Heal.Split.DivMean.site_zero', 'Heal.Split.DivMean.singular_rank', 'Heal.Split.Progression.prime_sharp', 'Heal.Split.Progression.pool_mass', 'Heal.Split.Progression.bags_exist', 'Heal.Split.Progression.hit_bound', 'Heal.Split.Progression.disjoint_menu', 'Heal.Split.Progression.equation7', 'Heal.Split.Progression.tuple_exists', 'Heal.Split.Progression.params_uniform', 'Heal.Split.Large.local_size', 'Heal.Split.Large.any_cube', 'Heal.Split.Large.wide_count', 'Heal.Split.Large.wide_sum', 'Heal.Split.Large.normals_sum', 'Heal.Split.Large.slice_count', 'Heal.Split.Large.slice_price', 'Heal.Split.Large.mode_total', 'Heal.Split.Large.covered_weight', 'Heal.Split.Large.covered_total', 'Heal.Split.Large.rest_cases', 'Heal.Split.Large.from_rest', 'Heal.Split.Large.all_same', 'Heal.Split.Large.nonflat', 'Heal.Split.Large.equation29', 'Heal.Split.Large.fixed_labels', 'Heal.Split.Large.singleton_x', 'Heal.Split.Large.singleton_small', 'Heal.Split.Large.variable_labels', 'Heal.Split.Large.big_repeat', 'Heal.Split.Large.price_changed', 'Heal.Split.Large.weightA', 'Heal.Split.Large.weightB', 'Heal.Split.Large.collect', 'Heal.Split.Large.from_costs', 'Heal.Split.Large.equation33', 'Heal.Split.Large.step_size', 'Heal.Split.Large.step_price', 'Heal.Split.Large.one_segment', 'Heal.Split.Large.vector_total', 'Heal.Split.Large.reciprocal', 'Heal.Split.Large.seq_total', 'Heal.Split.Large.direct', 'Heal.Split.Large.aligned_bound', 'Heal.Split.Large.singular', 'Heal.Split.Large.from_normals', 'Heal.Split.Ex.ex_count', 'Heal.Split.Ex.sigma_large', 'Heal.Split.Ex.equation32', 'Heal.Split.Ex.package_bound', 'Heal.Split.Ex.positive_part', 'Heal.Split.Ex.zero_part', 'Heal.Split.Ex.by_source', 'Heal.Split.Ex.incidence_eq', 'Heal.Split.Ex.reduce_ex', 'Heal.Split.Ex.factor_count', 'Heal.Split.Ex.price_limit', 'Heal.Split.Ex.straight_count', 'Heal.Split.Ex.digits_on_line', 'Heal.Split.Ex.mark_prod', 'Heal.Split.Ex.marked_total', 'Heal.Split.Ex.mark_choice', 'Heal.Split.Ex.low_mark', 'Heal.Split.Ex.low_sum', 'Heal.Split.Ex.absorb', 'Heal.Split.Ex.rank_bound', 'Heal.Split.Ex.exceptional_bound', 'Heal.Split.Ex.from_short', 'Heal.Split.Act.active_class', 'Heal.Split.Act.MLR', 'Heal.Split.Act.count_choices', 'Heal.Split.Act.special_cold', 'Heal.Split.Act.flat_cold', 'Heal.Split.Act.loss', 'Heal.Split.Act.equation26', 'Heal.Split.Act.short_count', 'Heal.Split.Act.nonzero_price', 'Heal.Split.Act.short_eq', 'Heal.Split.Act.nonzero_mean', 'Heal.Split.Act.from_two', 'Heal.Split.Random.unit_det', 'Heal.Split.Random.recover', 'Heal.Split.Random.plane_size', 'Heal.Split.Random.threeOn_bound', 'Heal.Split.Random.twoOn_bound', 'Heal.Split.Random.fixed_hits', 'Heal.Split.Random.changed_hits', 'Heal.Split.Random.local_active', 'Heal.Split.Random.hot_geometry', 'Heal.Split.Random.every_det', 'Heal.Split.Random.strong_site', 'Heal.Split.Random.flat_det', 'Heal.Split.Random.local_mean', 'Heal.Split.Random.all_sites', 'Heal.Split.Random.joint_price', 'Heal.Split.Random.label_price', 'Heal.Split.Random.joint_active', 'Heal.Split.Random.choose_turn', 'Heal.Split.Random.from_zero', 'Heal.Split.Closing.new_uniform', 'Heal.Split.Closing.good_candidate', 'Heal.Split.Closing.exact_digits', 'Heal.Split.Closing.point_count', 'Heal.Split.Closing.fixed_local', 'Heal.Split.Closing.fixed_obstruction', 'Heal.Split.Closing.recover_loc', 'Heal.Split.Closing.changed_count', 'Heal.Split.Closing.change_local', 'Heal.Split.Closing.change_bound', 'Heal.Split.Closing.conditional', 'Heal.Split.Closing.panel_estimate', 'Heal.Split.Closing.combined_cost', 'Heal.Split.Closing.width_saving', 'Heal.Split.Closing.cost_algebra', 'Heal.Split.Closing.ticket_bound', 'Heal.Split.Closing.pay', 'Heal.Split.Closing.price_total', 'Heal.Split.Closing.component_count', 'Heal.Split.Closing.lump_sum', 'Heal.Split.Closing.burden_total', 'Heal.Split.Closing.per_label', 'Heal.Split.Closing.invoice_dominates', 'Heal.Split.Closing.zero_total', 'Heal.Split.Closing.zero_supply', 'Heal.Split.Closing.short_supply', 'Heal.Split.Closing.estimates', 'Heal.Split.Closing.equation16', 'Heal.Split.Closing.moment_supply', 'Heal.Split.Closing.heilbronn', 'Heal.Split.Closing.unit_square')
    expected = set(re.findall(r"^#print axioms (\S+)", (tmp/"Audit.lean").read_text(encoding="utf-8-sig"), re.M))
    audited = set(re.findall(r"^'((?:Heal)\.\S+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M))
    if not set(targets) <= expected or len(expected) != 1216 or audited != expected:
        raise RuntimeError("Missing theorem audit")
    replay = run("--run","Replay.lean",*mods)
    if "PASS kernel replay" not in replay or any(("Replayed "+t+",") not in replay for t in targets):
        raise RuntimeError("Missing main replay")
    if set(re.findall(r"^Replayed ((?:Heal)\.[^,]+),", replay, re.M)) != expected: raise RuntimeError("Incomplete replay")
    print("PASS clean verification",len(mods),"modules",flush=True)
if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=os.environ.get("HEAL_TMP"),prefix="clean-") as folder:
        verify(Path(folder))
