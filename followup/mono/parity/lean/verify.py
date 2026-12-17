"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "SplitClass SplitScores SplitRound SplitFarey SplitCover SplitCode SplitShape SplitPairs SplitDelete SplitMean SplitKeep SplitSpace".split()
TARGETS = "Reveal.Layers.same_mixed Reveal.Layers.tag_mixed Reveal.Layers.same_odd Reveal.Layers.signs Reveal.Layers.tails Reveal.Layers.family_share Reveal.Layers.test_half Reveal.Layers.test_strip Reveal.Layers.signed_squares Reveal.Layers.mixed_rate Reveal.Layers.all_rate Reveal.Layers.risk_slack Reveal.Layers.savings Reveal.Layers.middle_only Reveal.Layers.width_extra Reveal.Layers.edge_relax Reveal.Layers.edge_bound Reveal.Layers.trapezoid Reveal.Layers.prefix_sub Reveal.Layers.certified_order Reveal.Layers.distinct_tags Reveal.Layers.integer_cover Reveal.Layers.signed_width Reveal.Layers.unique_reduced Reveal.Layers.ordered_gap Reveal.Layers.cell_mono Reveal.Layers.cell_unique Reveal.Layers.strip_card Reveal.Layers.sum_cover Reveal.Layers.mul_cover Reveal.Layers.list_card Reveal.Layers.words_count Reveal.Layers.lift_cost Reveal.Layers.at_height Reveal.Layers.to_band Reveal.Layers.at_point Reveal.Layers.anchor_rule Reveal.Layers.read_back Reveal.Layers.short_mem Reveal.Layers.lies Reveal.Layers.zone_card Reveal.Layers.zone_mem Reveal.Layers.all_src Reveal.Layers.joins_size Reveal.Layers.joins_mem Reveal.Layers.joins_card Reveal.Layers.cut_card Reveal.Layers.hit_cut Reveal.Layers.remove_sub Reveal.Layers.remove_cost Reveal.Layers.remove_avoids Reveal.Layers.retained_sub Reveal.Layers.retained_good Reveal.Layers.dichotomy Reveal.Layers.hit_mean Reveal.Layers.mean_rule Reveal.Layers.mean_bound Reveal.Layers.price_bound Reveal.Layers.exists_great Reveal.Layers.finite_avoidance Reveal.Layers.two_ok Reveal.Layers.two_avoid Reveal.Layers.no_hit Reveal.Layers.spacing Reveal.Layers.finite_spacing".split()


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
    with TemporaryDirectory(prefix="splitspace-") as name:
        verify(Path(name))
