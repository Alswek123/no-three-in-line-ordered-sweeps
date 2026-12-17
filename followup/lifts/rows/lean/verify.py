"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "RowDef RowNine RowGap RowScale RowBudget RowHazard RowVariance RowGrid RowDecode RowRoute RowAnchor RowCover RowBridge".split()
TARGETS = "RowPacking.wt_le RowPacking.hit_le RowPacking.total_weight RowPacking.flat_three RowPacking.cap_three RowPacking.on_flat RowPacking.to_lp RowPacking.distinct RowPacking.monochrome RowPacking.proj_first RowPacking.proj_second RowPacking.size RowPacking.in_board RowPacking.pick_size RowPacking.pick_free RowPacking.cost_test RowPacking.lp_sum RowPacking.integer_bound RowPacking.fractional_bound RowPacking.exact_nine RowPacking.quad_pos RowPacking.quad_exp RowPacking.quad_factor RowPacking.quad_product RowPacking.exists_small RowPacking.normaliser RowPacking.finite_choice RowPacking.survives RowPacking.split_ratio RowPacking.split_exp RowPacking.inverse_growth RowPacking.omit_growth RowPacking.pair_drift RowPacking.square_sum RowPacking.variance_identity RowPacking.shared_bound RowPacking.two_parts RowPacking.grid_divisor RowPacking.same_residue RowPacking.rank_two RowPacking.shear RowPacking.scale_two RowPacking.block_loss RowPacking.path_loss RowPacking.fractional_path RowPacking.cycle_cap RowPacking.exact_link RowPacking.alternating RowPacking.true_loss RowPacking.narrower RowPacking.all_signs RowPacking.boundary_growth RowPacking.small_rep RowPacking.cross_amount RowPacking.residue_margin RowPacking.route RowPacking.offset RowPacking.even_and_odd RowPacking.bounded_restrict RowPacking.bounded_enlarge RowPacking.unchanged RowPacking.relocate RowPacking.extended_box RowPacking.full_lp RowPacking.shifted RowPacking.bound_iff RowPacking.shifted_line RowPacking.fibre RowPacking.cover_displacements RowPacking.count_displacements RowPacking.bridge".split()


def verify(tmp):
    env = os.environ.copy()
    deps = [str(Path(x).resolve()) for x in env.get("LEAN_PATH","").split(os.pathsep)
            if x and x != '.' and Path(x).resolve() not in {ROOT,ROOT.parent}]
    env["LEAN_PATH"] = os.pathsep.join([str(tmp)] + deps)

    def run(*args):
        result = subprocess.run(["lean","-j","1","-s","32768",*args], cwd=tmp, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf8", errors="replace")
        print(result.stdout,end="",flush=True)
        result.check_returncode()
        if any(mark in result.stdout for mark in ("sorryAx","declaration uses","PANIC","error:","warning:")):
            raise RuntimeError("untrusted dependency")
        return result.stdout

    for m in MODULES + ["Replay"]:
        name = m + ".lean"
        source = ROOT / name
        (tmp/name).write_bytes(source.read_bytes())
        if m != "Replay":
            print("Checking",m,flush=True)
            run("-o",m+".olean",name)
    log = run("--run","Replay.lean",*MODULES)
    if "PASS kernel replay" not in log or any(
            "Replayed "+t+"," not in log for t in TARGETS):
        raise RuntimeError("incomplete replay")


if __name__=="__main__":
    print(subprocess.check_output(["lean","--version"],text=True).strip(),flush=True)
    with TemporaryDirectory(prefix="rowbridge-") as name:
        verify(Path(name))
