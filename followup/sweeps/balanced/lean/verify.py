"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "BalanceTrial BalanceCap BalanceTriple BalanceGeometry BalancePrice BalanceCost BalanceSimplex BalanceGreedy BalanceLaw BalanceSets BalanceRestore BalanceFinite BalanceExample".split()
TARGETS = "Balance.multiplier Balance.cov_step Balance.product_law Balance.pair_discount Balance.paid_trial Balance.choose_branch Balance.tilted_coin Balance.rounded_restore Balance.short_update Balance.long_update Balance.short_safe Balance.long_safe Balance.short_factor Balance.linear_budget Balance.floor_mark Balance.triple_trigger Balance.triple_mono Balance.divisor_line Balance.divisor_spacing Balance.shell Balance.new_trial Balance.remove_one Balance.weighted_pass Balance.clip_mix Balance.large_prefix Balance.small_prefix Balance.tail_identity Balance.sorted_price Balance.center_step Balance.center_terminal Balance.center_start Balance.cross_identity Balance.square_cover Balance.square_trigger Balance.lost Balance.high_cover Balance.row_error Balance.change_injective Balance.positive_solution Balance.corner_mass Balance.exact_mix Balance.residual_energy Balance.greedy Balance.priced_average Balance.mix_total Balance.law_of_prices Balance.ind_total Balance.row_total Balance.mass_apply Balance.row_law Balance.balanced_of_prices Balance.law_mix Balance.restore Balance.count_law Balance.Example.coordinates Balance.Example.injective Balance.Example.norm Balance.Example.rows Balance.Example.marginals Balance.Example.count_five Balance.Example.target_sum Balance.Example.last_site Balance.Example.exact_example".split()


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
    with TemporaryDirectory(prefix="balancerestore-") as name:
        verify(Path(name))
