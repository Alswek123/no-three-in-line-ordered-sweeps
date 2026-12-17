"""Rebuild local modules and replay their proofs. Requires Lean 4.19.0,
with Mathlib v4.19.0 and its dependencies built and on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = "DiamondClip DiamondOrder DiamondSum DiamondConstants DiamondSpacing DiamondDepend DiamondRemove DiamondTail DiamondEmpty".split()
TARGETS = "Reveal.Diamond.clip_range Reveal.Diamond.clip_square Reveal.Diamond.clip_linear Reveal.Diamond.clip_cube Reveal.Diamond.clip_tangent Reveal.Diamond.optimal_scale Reveal.Diamond.order_cube Reveal.Diamond.clipped_total Reveal.Diamond.unclipped_total Reveal.Diamond.marginal Reveal.Diamond.split_missing Reveal.Diamond.pi_upper Reveal.Diamond.weaken Reveal.Diamond.arbitrary Reveal.Diamond.pbonus Reveal.Diamond.full Reveal.Diamond.half Reveal.Diamond.dm5 Reveal.Diamond.dm0 Reveal.Diamond.dm1 Reveal.Diamond.dm2 Reveal.Diamond.dm3 Reveal.Diamond.dm4 Reveal.Diamond.short_support Reveal.Diamond.residue_group Reveal.Diamond.unit_error Reveal.Diamond.Depend.Model.remove Reveal.Diamond.Depend.Model.compare_hit Reveal.Diamond.Depend.Model.upper Reveal.Diamond.Depend.Model.finite_tail Reveal.Diamond.Depend.Model.tail_fraction Reveal.Diamond.Depend.Model.short_removal Reveal.Diamond.Depend.Model.lower".split()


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
    with TemporaryDirectory(prefix="diamondempty-") as name:
        verify(Path(name))
