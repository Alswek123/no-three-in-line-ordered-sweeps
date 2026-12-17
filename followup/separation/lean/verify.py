"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "FareyBase FareyPairs FareyCode FareyBlock FareyShift FareyBins FareyCover FareyDelete FareyCost FareyFour FareyFinal FareyLarge FareySmall FareyKeep FareyRare FareyTheorem FareyLabels FareyGrid FareyAngle".split()
TARGETS = "Separation.apart_swap Separation.couples_mem Separation.count_inj Separation.couples_bound Separation.split_vec Separation.on_ray Separation.distances Separation.code_of_collinear Separation.coded_det Separation.block_count Separation.block_mem Separation.loose_bound Separation.tight_bound Separation.piece_bound Separation.pool_bound Separation.pool_mem Separation.six_size Separation.five_size Separation.six_bound Separation.five_bound Separation.six_cover Separation.five_cover Separation.avoidance Separation.trim_sub Separation.trim_cost Separation.trim_works Separation.hit_mean Separation.price Separation.expected_cost Separation.extraction Separation.same_line Separation.two_kinds Separation.combined Separation.price_log Separation.logarithmic_extraction Separation.realize Separation.same_height Separation.apart_bound Separation.Good.product Separation.gap_estimates Separation.large_unique Separation.smallBlock_bound Separation.small_size Separation.small_bound Separation.small_cover Separation.wide_delete Separation.keep_sub Separation.keep_valid Separation.wide_cost Separation.keep_cost Separation.tall Separation.short_forces_tall Separation.Far.unique Separation.Far.dichotomy Separation.Far.directions Separation.Far.shapes Separation.one_label_unique Separation.direction_case Separation.shape_case Separation.Triple.reduced Separation.match_code Separation.dir_code Separation.raw_cases Separation.Rare.label Separation.all_directions Separation.all_ratios Separation.grid_labels Separation.volume_le Separation.gap_le Separation.global_gap Separation.incident_gap Separation.incident_labels".split()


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
    with TemporaryDirectory(prefix="fareyangle-") as name:
        verify(Path(name))
