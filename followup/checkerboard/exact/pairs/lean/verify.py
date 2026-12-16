"""Isolated Lean build and kernel replay of the two-interval criterion.

Use a built Mathlib v4.19.0 and Lean 4.19.0. No Python packages are needed.
"""

import argparse
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
base = here.parent / "necessity"
early = ["PairCheck", "PairDivide", "PairGrid", "PairTiles"]
necessary = ["PairedLaw", "PairedTail", "PairedWidth", "PairedCorner"]
analytic = [
    "PairSolve",
    "PairBound",
    "PairRatio",
    "PairBand",
    "PairValid",
    "PairEnds",
    "PairSites",
    "PairPrice",
    "PairScheme",
    "PairSticks",
    "PairPatch",
    "PairOffsets",
    "PairLaws",
    "PairReflect",
    "PairMeasure",
    "PairProject",
    "PairRange",
    "PairTheorem",
]
pieces = [f"PairData{i:02d}" for i in range(1, 50)]
final = ["PairData", "PairFinal"]


def build(folder, theory, jobs):
    order = early + necessary + analytic
    if not theory:
        order += pieces + final
    env = os.environ.copy()
    ext = []
    for part in env.get("LEAN_PATH", "").split(os.pathsep):
        if part and Path(part).resolve() not in (here, base):
            ext.append(str(Path(part).resolve()))
    env["LEAN_PATH"] = os.pathsep.join([str(folder)] + ext)
    for name in order + ["PairReview"]:
        src = name + ".lean"
        root = base if name in necessary else here
        code = (root / src).read_text(encoding="utf8")
        (folder / src).write_bytes(code.encode("utf8"))

    def invoke(*args):
        result = subprocess.run(
            ["lean", "-j", "1", "-s", "32768", *args],
            check=False,
            cwd=folder,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf8",
            errors="replace",
        )
        out = result.stdout
        if out:
            print(out, end="", flush=True)
        result.check_returncode()
        if "sorryAx" in out or "declaration uses" in out:
            raise RuntimeError("unexpected dependency")
        return out

    def check(name):
        print("Checking", name, flush=True)
        out = invoke("-o", name + ".olean", name + ".lean")
        if name == "PairFinal":
            match = re.search(
                r"'PairTest\.two_intervals' depends on axioms:\s*\[([^]]*)\]", out
            )
            if not match or set(map(str.strip, match[1].split(","))) != {
                "propext",
                "Classical.choice",
                "Quot.sound",
            }:
                raise RuntimeError("unexpected axiom report")

    for name in early + necessary + analytic:
        check(name)
    if not theory:
        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(check, pieces))
        for name in final:
            check(name)
    print("Replaying proof terms against a clean library environment", flush=True)
    audit = invoke("--run", "PairReview.lean", *order)
    want = "PASS partial replay only" if theory else "PASS full kernel replay"
    if want not in audit:
        raise RuntimeError("incomplete replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--theory",
        action="store_true",
        help="partial check only, omit the finite cover and the unconditional theorem",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=1,
        help="independent data files to compile at once (default 1)",
    )
    opts = parser.parse_args()
    if opts.jobs < 1:
        parser.error("jobs must be positive")
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    with TemporaryDirectory(prefix="pair-proof-") as work:
        build(Path(work), opts.theory, opts.jobs)
