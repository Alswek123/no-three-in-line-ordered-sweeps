"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "GridShifts GridEnergy GridPairs GridNearby GridPeak GridGroups GridScore GridPack".split()
TARGETS = "GridDensity.moved_card GridDensity.mem_moved GridDensity.mult_zero GridDensity.mult_formula GridDensity.overlap GridDensity.square_hits GridDensity.sum_limit GridDensity.numerics GridDensity.large_second GridDensity.large_score GridDensity.no_chain GridDensity.matching GridDensity.endpoints GridDensity.twenty_five GridDensity.block_count GridDensity.shifts_count GridDensity.member GridDensity.shift_box GridDensity.shift_even GridDensity.long_enough GridDensity.short_vector GridDensity.area_bound GridDensity.cap GridDensity.band_loss GridDensity.curve_loss GridDensity.density_bound GridDensity.curves_count GridDensity.disjoint_upper GridDensity.restrict_legal GridDensity.take_pairs GridDensity.extract GridDensity.count_all GridDensity.score_drop GridDensity.score_if_few GridDensity.robust GridDensity.radius_small GridDensity.radius_ten".split()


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
    with TemporaryDirectory(prefix="gridpeak-") as name:
        verify(Path(name))
