"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "SweepHinge SweepArc SweepBin SweepEnvelope SweepMargin SweepStep SweepTurn SweepResult".split()
TARGETS = "MonoSweep.part_lerp MonoSweep.negative_corner MonoSweep.part_sum MonoSweep.square_sum MonoSweep.tangent_gap MonoSweep.tangent_upper MonoSweep.tangent_ends MonoSweep.secant_gap MonoSweep.arc_bound MonoSweep.rect_length MonoSweep.empty_cut MonoSweep.theta_bounds MonoSweep.restore MonoSweep.bin_upper MonoSweep.quad_integral MonoSweep.bin_integral MonoSweep.weighted_bin MonoSweep.certified_bin MonoSweep.pivot_bound MonoSweep.coordinates MonoSweep.same_ray MonoSweep.step_exists MonoSweep.step_unique MonoSweep.angle MonoSweep.turn_height MonoSweep.angular_peak MonoSweep.scale_mass MonoSweep.margin MonoSweep.line_margin MonoSweep.pi_margin MonoSweep.pair_margin MonoSweep.sweep_slack MonoSweep.pair_sum MonoSweep.Witness.bound MonoSweep.Witness.slack".split()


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
    with TemporaryDirectory(prefix="sweepresult-") as name:
        verify(Path(name))
