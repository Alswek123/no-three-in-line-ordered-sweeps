"""Check the contact set and quantitative stability in a fresh directory.
Requires Lean 4.19.0 and built Mathlib v4.19.0 on LEAN_PATH.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
base = here.parents[2] / "lean"

original = """Cubics Data Field Finite Reduction Aggregation Powers Primal Moments
Slices Simplex Uniqueness Mixture Parameters Segments Middle Support Prices Lower Dual Cover Costs Optimum Square Full""".split()


def start(where):
    sys.path.insert(0, str(base))
    from encode import encode
    if encode(base.parent / "exact/triangles.txt") != (base/"Data.lean").read_bytes():
        raise ValueError("Data.lean out of sync with triangles.txt")
    env = os.environ.copy()
    paths = [str(Path(s).resolve()) for s in env.get("LEAN_PATH", "").split(os.pathsep)
             if s and Path(s).resolve() not in (base, here)]
    env["LEAN_PATH"] = os.pathsep.join([str(where)] + paths)

    def run(*args):
        res = subprocess.run(["lean", "-j", "2", "-s", "32768", *args], cwd=where, env=env,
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
        data = (base if m in original else here)/src
        (where/src).write_bytes(data.read_bytes())
        return run("-o", m+".olean", src)
    return check, run

new = """Margins Steep Octagons Locus AllContacts Diamond Capacities Saturation Routing Channels Split
PackingCone PackingTests CompactCriterion ForcedSplit""".split()
targets = """Board.full_contacts
Board.Realization.packing_exists
Board.Profile.all_contacts
Board.Profile.contact_distance
Board.Profile.mass_bound
Board.Profile.projection_split
Board.Profile.split_mass
Board.repair_rectangle
CompactPacking.criterion
Board.square_optimum""".split()


def finish(where, check, run):
    for name in new:
        out = check(name)
        if name == "ForcedSplit":
            match = re.search(r"'Board\.full_contacts' depends on axioms:\s*\[([^]]*)\]", out)
            if not match or set(map(str.strip, match[1].split(","))) != {
                    "propext","Classical.choice","Quot.sound"}:
                raise RuntimeError("unexpected axiom report")
    print("Running the kernel check", flush=True)
    (where/"RoomReview.lean").write_bytes((here/"RoomReview.lean").read_bytes())
    log = run("--run","RoomReview.lean",*(original + new))
    if "PASS kernel replay" not in log or any("Replayed "+t+"," not in log for t in targets):
        raise RuntimeError("incomplete replay")


if __name__ == "__main__":
    print(subprocess.check_output(["lean","--version"], text=True).strip(), flush=True)
    with TemporaryDirectory(prefix="room-check-") as tmp:
        where = Path(tmp)
        check, run = start(where)
        for name in original:
            check(name)
        finish(where, check, run)
