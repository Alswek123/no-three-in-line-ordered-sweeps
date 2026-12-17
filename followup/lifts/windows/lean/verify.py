"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "WinParity WinExpand WinMom WinKernel WinOK WinHit WinClause WinVolume WinPivot WinPrune WinProtect WinFactors WinProduct WinAffine WinTransfer WinLines WinLift WinEar WinBand WinCentre".split()
TARGETS = "Reveal.Bundles.delta_le Reveal.Bundles.delta_single_add Reveal.Bundles.delta_single_erase Reveal.Bundles.bd_empty Reveal.Bundles.bd_single Reveal.Bundles.bd_insert Reveal.Bundles.bd_step Reveal.Bundles.bd_delta Reveal.Bundles.sign_step Reveal.Bundles.sign_delta Reveal.Bundles.delta_card Reveal.Bundles.size_boundary Reveal.Bundles.expanding Reveal.Bundles.short_of_small Reveal.Bundles.short_unique Reveal.Bundles.repr Reveal.Bundles.norm Reveal.Bundles.edge Reveal.Bundles.from_ne Reveal.Bundles.centered Reveal.Bundles.compose Reveal.Bundles.shift Reveal.Bundles.block Reveal.Bundles.sum_divR Reveal.Bundles.block_psd Reveal.Bundles.psd Reveal.Bundles.init Reveal.Bundles.form_add Reveal.Bundles.form_smul Reveal.Bundles.OK.lower Reveal.Bundles.OK.add Reveal.Bundles.OK.scale Reveal.Bundles.OK.eq_on Reveal.Bundles.OK.mass Reveal.Bundles.hit_product Reveal.Bundles.OK.tick Reveal.Bundles.hit_complement Reveal.Bundles.OK.relation Reveal.Bundles.OK.pair Reveal.Bundles.OK.identities Reveal.Bundles.OK.capacity Reveal.Bundles.cramer_linear Reveal.Bundles.exchange Reveal.Bundles.compare_volume Reveal.Bundles.bounded_volume Reveal.Bundles.volume_gap Reveal.Bundles.pay_range Reveal.Bundles.factor_pos Reveal.Bundles.score_upper Reveal.Bundles.score_start Reveal.Bundles.factor_update Reveal.Bundles.pivot Reveal.Bundles.discard_mass Reveal.Bundles.allowed_insert Reveal.Bundles.prune_or Reveal.Bundles.prune Reveal.Bundles.Stable.control Reveal.Bundles.protected_sum Reveal.Bundles.Stable.protect Reveal.Bundles.Safe.weaken Reveal.Bundles.Safe.add Reveal.Bundles.Safe.scale Reveal.Bundles.Safe.comp Reveal.Bundles.Safe.id Reveal.Bundles.Safe.zero Reveal.Bundles.Safe.sum Reveal.Bundles.Safe.ind Reveal.Bundles.Safe.clause Reveal.Bundles.word_safe Reveal.Bundles.lower_product Reveal.Bundles.absolute_product Reveal.Bundles.word_psd Reveal.Bundles.Safe.nonnegTerm Reveal.Bundles.min_cube Reveal.Bundles.safe_affine Reveal.Bundles.safe_shift Reveal.Bundles.safe_bounds Reveal.Bundles.baseOK Reveal.Bundles.transfer Reveal.Bundles.match_other Reveal.Bundles.match_lifts Reveal.Bundles.near_product Reveal.Bundles.near_sum Reveal.Bundles.abs_prod_le Reveal.Bundles.near_mid Reveal.Bundles.near_end Reveal.Bundles.zero_if_near Reveal.Bundles.rotation_rigidity Reveal.Bundles.same_ratio Reveal.Bundles.one_edge Reveal.Bundles.total Reveal.Bundles.cover Reveal.Bundles.cheap Reveal.Bundles.private_star Reveal.Bundles.reduce_family Reveal.Bundles.line_square Reveal.Bundles.signed_pairs Reveal.Bundles.pair_bound Reveal.Bundles.covariance_bound Reveal.Bundles.dense_count Reveal.Bundles.deletion_density Reveal.Bundles.log_margin Reveal.Bundles.fractional_cut Reveal.Bundles.scalar_score Reveal.Bundles.restore_score Reveal.Bundles.exact_mass".split()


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
    with TemporaryDirectory(prefix="winlift-") as name:
        verify(Path(name))
