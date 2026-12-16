"""Build and independently replay the uniqueness of the marked weights with Lean 4.19.0.

Requires a built Mathlib v4.19.0 and its search path, plus a standard Python.
"""

import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
base = here.parent.parent / "lean"
order = [
    "Cubics",
    "Field",
    "Reduction",
    "Powers",
    "Aggregation",
    "Data",
    "Finite",
    "Primal",
    "Moments",
    "Slices",
    "Simplex",
    "Uniqueness",
    "Mixture",
    "RankNorm",
    "RankSpecialize",
    "RankCalc",
    "RankInverse",
    "RankAttach",
    "RankMatrix",
    "RankLift",
    "RankWeights",
    "RankProduct01",
    "RankProduct02",
    "RankProduct03",
    "RankProduct04",
    "RankProduct05",
    "RankProduct06",
    "RankProduct07",
    "RankProduct08",
    "RankProduct",
    "RankFinal",
]


def build(folder):
    env = os.environ.copy()
    paths = [folder]
    for part in env.get("LEAN_PATH", "").split(os.pathsep):
        if part and Path(part).resolve() not in (here, base):
            paths.append(Path(part).resolve())
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    for name in order + ["RankReview"]:
        src = name + ".lean"
        root = here if name.startswith("Rank") else base
        code = (root / src).read_text(encoding="utf8")
        (folder / src).write_bytes(code.encode("utf8"))

    def run(*args):
        proc = subprocess.run(
            ["lean", "-j", "1", "-s", "32768", *args],
            check=False,
            cwd=folder,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf8",
            errors="replace",
        )
        out = proc.stdout
        if out:
            print(out, end="", flush=True)
        proc.check_returncode()
        if "sorryAx" in out or "declaration uses" in out:
            raise ValueError("unexpected dependency")
        return out

    for name in order:
        print("Checking", name, flush=True)
        out = run("-o", name + ".olean", name + ".lean")
        if name == "RankFinal":
            for item in ("full_rank", "unique_weights", "indispensable"):
                key = rf"'Board\.Rank\.{item}' depends on axioms:\s*\[([^\]]*)\]"
                report = re.search(key, out)
                if not report or set(map(str.strip, report[1].split(","))) != {
                    "propext",
                    "Classical.choice",
                    "Quot.sound",
                }:
                    raise ValueError("unexpected axiom report for " + item)
    print("Replaying against a fresh library environment", flush=True)
    out = run("--run", "RankReview.lean", *order)
    if "PASS kernel replay of the marked profiles" not in out:
        raise RuntimeError("incomplete replay")


if __name__ == "__main__":
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    with TemporaryDirectory(prefix="profile-proof-") as tmp:
        build(Path(tmp))
