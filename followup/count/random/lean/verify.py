"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "GridProblem InfoLoss PrimitiveBoxes UniformFamily TwoDraws Average Marked LineRisk Atlas Blocked GridLines RevealDrop TotalDrop FamilyCount LinePrices RevealMain GrowthCost ShuffleProblem PoolEntropy PoolCost ShuffleCost ShufflePlot ShuffleMain PoolRows PoolMain PairTransfer PairSquare PairTruncate PairWitness".split()
TARGETS = "Reveal.Grid.allowed Reveal.Grid.weights Reveal.Grid.volume Reveal.Atlas.Weights.gain Reveal.Family.all_entropy Reveal.Shuffle.pool_entropy Reveal.Shuffle.pool_light Reveal.Shuffle.avg_pool Reveal.Shuffle.for_pool Reveal.Shuffle.drop_twice Reveal.Shuffle.two_drops Reveal.Shuffle.step_cost Reveal.Shuffle.cubic_cost Reveal.Shuffle.iterated_one Reveal.Shuffle.ratio Reveal.Shuffle.full_cost Reveal.Shuffle.log_tail Reveal.Shuffle.family_tail Reveal.Shuffle.completions Reveal.Shuffle.cover_plot Reveal.Shuffle.winner_count Reveal.Shuffle.falling_cost Reveal.Shuffle.restriction Reveal.Shuffle.random_permutation Reveal.Shuffle.pool_size Reveal.Shuffle.fit_count Reveal.Shuffle.eligible Reveal.Shuffle.slot_count Reveal.Shuffle.two_slots Reveal.Shuffle.control Reveal.Shuffle.one_slot Reveal.Shuffle.random_rows Reveal.Shuffle.fee_dual Reveal.Shuffle.dropped Reveal.Shuffle.inflated Reveal.Shuffle.pair_scalar Reveal.Shuffle.transfer Reveal.Shuffle.gram_formula Reveal.Shuffle.expand_square Reveal.Shuffle.predictive_square Reveal.Shuffle.remove_diagonal Reveal.Shuffle.thin Reveal.Shuffle.exclusive_identity Reveal.Shuffle.solo Reveal.Shuffle.shared Reveal.Shuffle.overlap_line Reveal.Shuffle.quadratic_loss Reveal.Shuffle.overlap_rms Reveal.Shuffle.overlap_family Reveal.Shuffle.double_formula Reveal.Shuffle.repeated_witness".split()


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
    with TemporaryDirectory(prefix="poolmain-") as name:
        verify(Path(name))
