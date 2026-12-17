"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os, sys
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PRIOR = "Matching DoubleMap Problem Doubled Cubics Field Cash Reduction Powers Aggregation Data Finite Primal Moments Slices Simplex Uniqueness Mixture Support Parameters Segments Middle Prices Lower Dual CashLift Cover Costs Optimum Square Full LineBill Lattice Bills Bands Volume Bias NormIdentity NormBound Curvature Window Tickets Rounding GridSites Sampling GridLower PriceSums SampleCover GridUpper Midpoints Packing Separation Checkerboard Dictionary Prellberg FiniteRate Sector Denominator Quantized Exceptional BillBound Conic Integral Board22 IntegerGap RectangleGap AxisCharge ResidueBox SmallSides StripeCap Ordinary Queens FourFive Exceptions AllQuotients Modulus".split()
CORE = "TorBasic TorPrimitive PowBasic PowViews PowGraph PowRoots PowRoom CSqBase CSqProd CSqCoef CSqSlopes CSqCharts CSqPairs CSqEnergy CSqWeighted CSqBound CSqLevels CSqShrink CSqAverage CSqBudget CSqRect CSqParity CSqMono CSqDivisor CSqGrowth CSqSurplus CSqAsymp".split()
MODULES = PRIOR + CORE + "CGridAxis CGridGap CGridBoth CGridResult CGridArea".split()
TARGETS = "TorusSix.line_iff TorusSix.cap_iff TorusCount.exists_bundle TorusCount.Frame.score_bound TorusCount.energy_lower TorusCount.energy_finer TorusCount.Bundle.overlap TorusCount.square TorusCount.cap_square TorusCount.blend_lower TorusCount.blended_cost TorusCount.rectangular TorusCount.cap_rectangular TorusCount.fewer TorusCount.two_by_one TorusCount.colour_bound TorusCount.cap_colour TorusCount.divisor_bound TorusCount.square_many TorusCount.colour_many TorusCount.cap_limit TorusCount.supersaturation TorusCount.all_lengths Prellberg.conjecture_one Prellberg.gap_four Rectangle.modular_four Rectangle.modular_excess TorusCount.mono_image TorusCount.stripes TorusCount.even_floor TorusCount.odd_blocks TorusCount.near_both TorusCount.four_targets TorusCount.checkerboard_targets TorusCount.finite_area TorusCount.area_exists TorusCount.all_areas".split()


core = ROOT.parent / "lean"
prior = (Path(sys.argv[1]).resolve() if len(sys.argv) > 1
         else ROOT.parents[2] / "checkerboard" / "lean")


def verify(tmp):
    env = os.environ.copy()
    deps = [str(Path(x).resolve()) for x in env.get("LEAN_PATH","").split(os.pathsep)
            if x and x != '.' and Path(x).resolve() not in {ROOT,ROOT.parent,prior,core}]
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
        source = (prior if m in PRIOR else core if m in CORE else ROOT) / name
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
    with TemporaryDirectory(prefix="gridtests-") as name:
        verify(Path(name))
