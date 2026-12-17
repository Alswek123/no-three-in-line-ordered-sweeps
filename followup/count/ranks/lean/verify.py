"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "InfoLoss UniformFamily TwoDraws Average Marked LineRisk Atlas Blocked RankClip RankCubes RankCharge RankLayers RankLine RankLift RankCycle RankInput RankLocal RankBernstein RankFlow RankFamily RankCombine RankSize RankMain".split()
TARGETS = "Reveal.Family.all_entropy Reveal.Family.symmetry Reveal.Atlas.legal.reject Reveal.Atlas.legal.only Reveal.PairLaw.identity Reveal.Ranked.cap_small Reveal.Ranked.cap_large Reveal.Ranked.tangent Reveal.Ranked.deleted Reveal.Ranked.shrink Reveal.Ranked.cap_drop Reveal.Ranked.stack_cube Reveal.Ranked.threshold_prefix Reveal.Ranked.lift_charge Reveal.Ranked.cut_cube Reveal.Ranked.line Reveal.Ranked.paid_line Reveal.Ranked.Menu.use_cube Reveal.Ranked.local_charge Reveal.Ranked.falling Reveal.Ranked.adaptive_loss Reveal.Ranked.recent_bound Reveal.Ranked.weighted_reveal Reveal.Ranked.whole_cell Reveal.Ranked.cubic_minor Reveal.Ranked.flow Reveal.Ranked.begin_count Reveal.Ranked.step_reward Reveal.Ranked.finite_count Reveal.Ranked.controlled_count".split()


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
    with TemporaryDirectory(prefix="rankmain-") as name:
        verify(Path(name))
