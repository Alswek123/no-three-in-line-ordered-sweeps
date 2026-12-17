"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "PlaneHinge PlaneArc PlaneBin PlaneEnvelope PlaneMargin PlaneResult".split()
TARGETS = "PlaneSweep.part_lerp PlaneSweep.negative_corner PlaneSweep.part_sum PlaneSweep.square_sum PlaneSweep.tangent_gap PlaneSweep.tangent_upper PlaneSweep.tangent_ends PlaneSweep.secant_gap PlaneSweep.arc_bound PlaneSweep.rect_length PlaneSweep.empty_cut PlaneSweep.theta_bounds PlaneSweep.restore PlaneSweep.bin_upper PlaneSweep.quad_integral PlaneSweep.bin_integral PlaneSweep.weighted_bin PlaneSweep.certified_bin PlaneSweep.pivot_bound PlaneSweep.angular_peak PlaneSweep.scale_mass PlaneSweep.margin PlaneSweep.line_margin PlaneSweep.pi_margin PlaneSweep.pair_margin PlaneSweep.sweep_slack PlaneSweep.pair_sum PlaneSweep.Witness.bound PlaneSweep.Witness.slack".split()


def verify(tmp):
    env = os.environ.copy()
    deps = [str(Path(x).resolve()) for x in env.get("LEAN_PATH","").split(os.pathsep)
            if x and x != '.' and Path(x).resolve() not in {ROOT,ROOT.parent}]
    env["LEAN_PATH"] = os.pathsep.join([str(tmp)] + deps)

    def run(*args):
        result = subprocess.run(["lean","-j","1","-s","65536",*args], cwd=tmp, env=env,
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
    with TemporaryDirectory(prefix="planeresult-") as name:
        verify(Path(name))
