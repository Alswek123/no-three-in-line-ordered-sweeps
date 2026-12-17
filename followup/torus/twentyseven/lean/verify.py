"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "TorBasic TorPrimitive CubeWitness CubeField CubeFiber CubeFrame CubeStrip CubeBeam CubeBudget CubeLocal CubePeak CubePattern CubeTurn CubeShape CubeRing CubeBlock CubeMeet CubeFine CubeSides CubeHorizontal CubeOne CubeCross CubeMoment CubeLow CubeCharge CubeQuad CubeTotal CubeExact CubeOrbit CubeArea".split()
TARGETS = "TorusSix.line_iff TorusSix.cap_iff Cube27.necessary Cube27.triples_ok Cube27.attained Cube27.line_of Cube27.planar Cube27.all_budget Cube27.sub_two Cube27.peak_simple Cube27.peak_three Cube27.pattern Cube27.turn_full Cube27.normal Cube27.Block.step_sum Cube27.Block.weight Cube27.horizontal_bad Cube27.no_one Cube27.forbid_five Cube27.two_rows Cube27.PairRows.front Cube27.PairRows.weighted Cube27.PairRows.quartet_a Cube27.PairRows.quartet_g Cube27.PairRows.relation Cube27.PairRows.total_low Cube27.PairRows.total_high Cube27.PairRows.contradiction Cube27.no_two Cube27.upper Cube27.torus_27 Cube27.projected_27 Cube27.bounded_iff Cube27.orbit_27 Cube27.area_implies_cap Cube27.area_witness Cube27.area_27".split()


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
    with TemporaryDirectory(prefix="cubearea-") as name:
        verify(Path(name))
