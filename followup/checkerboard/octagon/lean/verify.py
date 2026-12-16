"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SHARED = ROOT.parent.parent / "lean"
ROOM = SHARED.parent / "exact" / "room" / "lean"
ROOM_MODULES = "Margins Steep Locus Octagons AllContacts Diamond".split()
BASE = "Problem Conic Cubics Field Reduction Powers Aggregation Data Finite Primal Moments Slices Simplex Uniqueness Mixture Support Parameters Segments Middle Prices Lower Dual Cover Costs Optimum Square Full Curvature Window Tickets Rounding GridSites Sampling GridLower PriceSums SampleCover GridUpper Midpoints Packing Separation Checkerboard Dictionary Prellberg FiniteRate Integral".split()
LOCAL = "OctagonBoard OctagonMap OctagonPrice OctagonMass OctagonTransfer ScaleBoard OctagonForward Octagon OctagonLayers OctagonCorrection OctagonAdjusted OctagonQuadratic OctagonStability OctagonPairs OctagonAverage OctagonGap OctagonOdd OctagonMatched OctagonPeaks ContactStrips ContactFaces ContactGrid ContactEdges ContactSite ContactCharge ContactStability ContactLimit ContactMask ContactFit ContactAlign ContactCount ContactPolygons NoFillRate NoFillArithmetic NoFillAlgebra NoFillBlock NoFillSpread NoFillRigid NoFillLines NoFillIncidence NoFillZones NoFillScale NoFillSites NoFillRadial NoFillFull NoFillCounts NoFillSlices NoFillParts NoFillEdge NoFill".split()
MODULES = BASE + ROOM_MODULES + LOCAL
CONTACT = "discard stability equivalence mask_discard compare polygon_equivalence polygon_peaks polygons".split()
TARGETS = "concentration transfer equivalence critical stability square_stability across_scales quadratic_gap inverse misses matched subsequence".split()


def verify(tmp):
    env = os.environ.copy()
    deps = [str(Path(x).resolve()) for x in env.get("LEAN_PATH","").split(os.pathsep)
            if x and Path(x).resolve() not in {ROOT,ROOM,SHARED,SHARED.parent,ROOT.parent}]
    env["LEAN_PATH"] = os.pathsep.join([str(tmp)] + deps)

    def run(*args):
        result = subprocess.run(["lean","-j","1","-s","32768",*args], cwd=tmp, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf8", errors="replace")
        print(result.stdout,end="",flush=True)
        result.check_returncode()
        if "sorryAx" in result.stdout or "declaration uses" in result.stdout:
            raise RuntimeError("untrusted dependency")
        return result.stdout

    for m in MODULES + ["Replay"]:
        name = m + ".lean"
        source = (SHARED if m in BASE else ROOM if m in ROOM_MODULES else ROOT) / name
        (tmp/name).write_bytes(source.read_bytes())
        if m != "Replay":
            print("Checking",m,flush=True)
            run("-o",m+".olean",name)
    log = run("--run","Replay.lean",*MODULES)
    if "PASS kernel replay" not in log or any(
            "Replayed CheckSquare."+t+"," not in log for t in TARGETS) or any(
            "Replayed ContactBoard."+t+"," not in log for t in CONTACT) or any(
            "Replayed NoFill."+t+"," not in log for t in ("fractional_strict","mask_strict")):
        raise RuntimeError("incomplete replay")


if __name__=="__main__":
    print(subprocess.check_output(["lean","--version"],text=True).strip(),flush=True)
    with TemporaryDirectory(prefix="octagon-") as name:
        verify(Path(name))
