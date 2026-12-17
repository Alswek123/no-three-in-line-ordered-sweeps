"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "TorBasic TorPrimitive PowBasic PowViews PowGraph PowRoots PowRoom CSqBase CSqProd CSqCoef CSqSlopes CSqCharts CSqPairs CSqEnergy CSqWeighted CSqBound CSqLevels CSqShrink CSqAverage CSqBudget CSqRect CSqParity CSqMono CSqDivisor CSqGrowth CSqSurplus CSqAsymp".split()
TARGETS = "TorusSix.line_iff TorusSix.cap_iff TorusCount.exists_bundle TorusCount.Frame.score_bound TorusCount.energy_lower TorusCount.energy_finer TorusCount.Bundle.overlap TorusCount.square TorusCount.cap_square TorusCount.blend_lower TorusCount.blended_cost TorusCount.rectangular TorusCount.cap_rectangular TorusCount.fewer TorusCount.two_by_one TorusCount.colour_bound TorusCount.cap_colour TorusCount.divisor_bound TorusCount.square_many TorusCount.colour_many TorusCount.cap_limit TorusCount.supersaturation TorusCount.all_lengths".split()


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
    with TemporaryDirectory(prefix="csqasymp-") as name:
        verify(Path(name))
