"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "TorBasic TorPrimitive PowBasic PowViews PowGraph PowRoots PowRoom PowLayers PowLower PowScale PowDigits PowSplit PowSingle PowDouble PowUpper PowThreshold PowScore PowReduce PowPeriod SqBase SqBands SqCost SqHit SqFar SqTight SqBeam SqEven SqPeriod".split()
TARGETS = "TorusSix.line_iff TorusSix.cap_iff TorusPower.full_graph TorusPower.room_lower TorusPower.Graph.budget TorusPower.necessary TorusPower.binary_lower TorusPower.odd_lower TorusPower.pull_back TorusPower.obstruction TorusPower.no_collision TorusPower.single TorusPower.double_cap TorusPower.fill TorusPower.dyadic TorusPower.odd_threshold TorusPower.cut TorusPower.Threshold.which TorusPower.Threshold.periods TorusPower.binary_periods TorusPower.binary_period TorusPower.odd_period TorusPower.Square.parity TorusPower.Square.lower_count TorusPower.Square.tight_exists TorusPower.Square.beam_ub TorusPower.Square.beam_lb TorusPower.Square.even_cell TorusPower.Square.even_beam TorusPower.Square.impossible TorusPower.no_four TorusPower.odd_square_full TorusPower.odd_square_threshold TorusPower.odd_square_all TorusPower.odd_square_periods TorusPower.odd_square_period".split()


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
    with TemporaryDirectory(prefix="sqperiod-") as name:
        verify(Path(name))
