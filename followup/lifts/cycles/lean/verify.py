"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "CutPoints CutSlope CutBlocks CutStar CutData CutResult CutLoad CutPack CutPrice CutLP CutGap".split()
TARGETS = "CutBoard.check_witness CutBoard.cross CutBoard.collide CutBoard.registered CutBoard.separate CutBoard.cyclic CutBoard.check_legal CutBoard.witness_legal CutBoard.wt_le CutBoard.hit_le CutBoard.block_bounds CutBoard.many_bounds CutBoard.present CutBoard.parity CutBoard.total_weight CutBoard.xor_drop CutBoard.distinct_board CutBoard.board_card CutBoard.valid_blocks CutBoard.checked_size CutBoard.valid_board CutBoard.distinct_witness CutBoard.inside CutBoard.witness_subset CutBoard.witness_card CutBoard.node00 CutBoard.node01 CutBoard.node02 CutBoard.node03 CutBoard.node04 CutBoard.node05 CutBoard.node06 CutBoard.node07 CutBoard.node08 CutBoard.node09 CutBoard.node10 CutBoard.node11 CutBoard.parity_sum CutBoard.inconsistent CutBoard.upper CutBoard.exact_board CutBoard.bound_group CutBoard.checked_lines CutBoard.unpack CutBoard.passes_ok CutBoard.mass_total CutBoard.cover CutBoard.anchor_cover CutBoard.mass_check CutBoard.cost_capacity CutBoard.flat_three CutBoard.cap_three CutBoard.block_cap CutBoard.all_caps CutBoard.attainable CutBoard.half_sum CutBoard.upper_fractional CutBoard.exact_gap".split()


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
    with TemporaryDirectory(prefix="cutgap-") as name:
        verify(Path(name))
