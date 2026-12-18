"""Check 107 uniform triangle laws and the checkerboard optimum in a fresh directory.
Requires Lean 4.19.0 and built Mathlib v4.19.0 on LEAN_PATH.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
shared = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parents[1]
base = shared / "lean"
small = shared / "exact" / "room" / "small" / "lean"

original = """Cubics Data Field Finite Reduction Aggregation Powers Primal Moments
Slices Simplex Uniqueness Mixture Parameters Segments Middle Support Prices Lower Dual Cover Costs Optimum Square Full""".split()


def start(where):
    sys.path.insert(0, str(here))
    from encode import encode
    if encode(here.parent/"outer.txt") != (here/"Data.lean").read_bytes():
        raise ValueError("Data.lean out of sync with outer.txt")
    env = os.environ.copy()
    paths = [str(Path(s).resolve()) for s in env.get("LEAN_PATH", "").split(os.pathsep)
             if s and Path(s).resolve() not in (base, small, here)]
    env["LEAN_PATH"] = os.pathsep.join([str(where)] + paths)

    def run(*args):
        res = subprocess.run(["lean", "-j", "2", "-s", "98304", *args], cwd=where, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             encoding="utf-8", errors="replace")
        if res.stdout:
            print(res.stdout, end="", flush=True)
        res.check_returncode()
        if "sorryAx" in res.stdout or "declaration uses" in res.stdout:
            raise RuntimeError("unexpected dependency")
        return res.stdout

    def check(m):
        print("Checking", m, flush=True)
        src = m+".lean"
        data = here/src
        if not data.exists():
            data = small/src
        if not data.exists():
            data = base/src
        (where/src).write_bytes(data.read_bytes())
        return run("-o", m+".olean", src)
    return check, run

targets = "Board.allMoments Board.continuous_projections Board.rootExists Board.checkerboard_continuous_lower Board.continuous_optimum Board.square_optimum".split()


if __name__ == "__main__":
    print(subprocess.check_output(["lean","--version"], text=True).strip(), flush=True)
    with TemporaryDirectory(prefix="triangle-") as tmp:
        where = Path(tmp)
        check, run = start(where)
        for name in original:
            out = check(name)
        print("Running kernel replay", flush=True)
        (where/"AreaReview.lean").write_bytes((here/"AreaReview.lean").read_bytes())
        log = run("--run","AreaReview.lean",*original)
        if "PASS kernel replay" not in log or any("Replayed "+t+"," not in log for t in targets):
            raise RuntimeError("incomplete replay")
