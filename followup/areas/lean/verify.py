"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "CyclicProblem CyclicBase CyclicArc CyclicMoments CyclicIsolation CyclicPair CyclicCap AreaBase AreaBinary CyclicVanish CyclicTangents CyclicOval CyclicConic AreaFrame AreaProject AreaParam AreaFour AreaOval AreaCover AreaSeven AreaTwo AreaPencil AreaCounts AreaLocal AreaThree CyclicEightLocal CyclicEight CyclicEightBound AreaDivide AreaParity AreaMixed AreaRepetitions AreaTwelve AreaTwenty AreaSquare AreaFactors AreaThreshold AreaExamples AreaConic AreaScale AreaExact AreaNormalized".split()
TARGETS = "CyclicTriples.Cap.bound CyclicTriples.Oval.Arc.conic CyclicTriples.separated_false CyclicTriples.Eight.bound LatticeAreas.prime LatticeAreas.large_pair LatticeAreas.descent LatticeAreas.eight LatticeAreas.square_collision LatticeAreas.odd_square LatticeAreas.three_product LatticeAreas.Seven.impossible LatticeAreas.two_product LatticeAreas.Remainder.four_bound LatticeAreas.Remainder.twelve LatticeAreas.Remainder.twenty LatticeAreas.composite LatticeAreas.alternatives LatticeAreas.capacity LatticeAreas.every_modulus LatticeAreas.extra_modulus LatticeAreas.all_sizes LatticeAreas.exceptional LatticeAreas.twelve_points LatticeAreas.odd_sharp LatticeAreas.upper LatticeAreas.sharp_cases LatticeAreas.classification LatticeAreas.edge_iff LatticeAreas.normalize LatticeAreas.normalized LatticeAreas.scaled_iff LatticeAreas.common_iff LatticeAreas.checkerboard_iff LatticeAreas.every_area".split()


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
    with TemporaryDirectory(prefix="areanormalized-") as name:
        verify(Path(name))
