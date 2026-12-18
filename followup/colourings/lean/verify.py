"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "ArcReserve ArcCounting ArcInduct ArcBoard ArcConsequence ArcCubic ArcBernstein ArcIntegral ArcTotient ArcVariation ArcMesh ArcBlocks ArcDivisors ArcRiskSum ArcColumn ArcPairs ArcLayers ArcFinite ArcReflection ArcTransfer ArcCharge ArcLaw ArcCompensate ArcProcess ArcTail ArcOutputs ArcRefine".split()
TARGETS = "ArcColour.config_iff ArcColour.links_iff ArcColour.links_mono ArcColour.restrict_config ArcColour.clash_card ArcColour.extend_inj ArcColour.no_clash ArcColour.extend_config ArcColour.seeds_count ArcColour.growth ArcColour.reserve_colour ArcColour.finish ArcColour.board_rotate ArcColour.board_distinct ArcColour.board_finish ArcColour.choice_of_preparation ArcColour.uses_of_choice ArcColour.uses_all ArcColour.min_le ArcColour.gap_of_preparation ArcColour.diverges_of_preparation ArcColour.reflect ArcColour.envelope ArcColour.f_range ArcColour.hand_range ArcColour.translate ArcColour.product ArcColour.half1 ArcColour.half2 ArcColour.upper_J ArcColour.risk_margin ArcColour.saving ArcColour.diff7 ArcColour.int7 ArcColour.inner ArcColour.outer ArcColour.integral_margin ArcColour.low_is_lower ArcColour.zeta_floor ArcColour.H_bound ArcColour.tot_convolve ArcColour.tot_bound ArcColour.one_sided ArcColour.shifted_range ArcColour.average_range ArcColour.average_one_sided ArcColour.kernel_one_sided ArcColour.mesh_bound ArcColour.mesh_cap ArcColour.inner_mesh ArcColour.block_cap ArcColour.block_sum ArcColour.multiples_closed ArcColour.multiples_open ArcColour.share_sum ArcColour.tri_div ArcColour.exchange ArcColour.gap_to_blocks ArcColour.gap_cap ArcColour.sep ArcColour.sep_same ArcColour.choices_iff ArcColour.choices_count ArcColour.choices_real ArcColour.past_iff ArcColour.layer_iff ArcColour.past_shape ArcColour.past_gaps ArcColour.past_equation ArcColour.layer_card ArcColour.vertical_card ArcColour.point_range ArcColour.layer_mass ArcColour.mass_range ArcColour.layer_total ArcColour.risk_layers ArcColour.layer_range ArcColour.vertical_bound ArcColour.term_bound ArcColour.error_sum ArcColour.risk_cap ArcColour.twice ArcColour.point_turn ArcColour.average ArcColour.turn_eq ArcColour.turn_area ArcColour.turn_pair ArcColour.risk_reverse ArcColour.line_count ArcColour.line_bound ArcColour.before_strict ArcColour.back_strict ArcColour.cubic_profile ArcColour.cubic_duo ArcColour.preparation_of_transfer ArcColour.gap_of_transfer ArcColour.cum_diff ArcColour.charge_integral ArcColour.charged_exact ArcColour.count_margin ArcColour.mean_const ArcColour.mean_mono ArcColour.mean_add ArcColour.mean_sub ArcColour.mean_mul ArcColour.mean_mul_right ArcColour.mean_div ArcColour.mean_abs ArcColour.fair ArcColour.covariance ArcColour.short_identity ArcColour.long_identity ArcColour.jump_eq ArcColour.jump_zero ArcColour.jump_small ArcColour.centered ArcColour.pair_drift ArcColour.one_exp ArcColour.run_mono ArcColour.run_mul ArcColour.process_bound ArcColour.process_markov ArcColour.account_step ArcColour.tail ArcColour.capital_nonneg ArcColour.capital_bound ArcColour.ticket ArcColour.mean_sum ArcColour.run_sum ArcColour.output_count ArcColour.J_nonneg ArcColour.exact_coefficient ArcColour.gap_precise ArcColour.forward_precise ArcColour.backward_precise ArcColour.weighted_cost".split()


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
    with TemporaryDirectory(prefix="arctransfer-") as name:
        verify(Path(name))
