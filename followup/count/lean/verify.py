"""Compile all proof files from sources and replay in a library-only environment."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import re

HERE = Path(__file__).resolve().parent
NAMES = """GridProblem InfoLoss PrimitiveBoxes UniformFamily TwoDraws Average
Marked LineRisk Atlas Blocked GridLines
RevealDrop TotalDrop FamilyCount LinePrices RevealMain SaturatedProblem TwoInEach Saturated
SparseProblem GrowthCost SparseUpper TriangleCodes TriangleBound Extension GrowthStep BudgetLog SupportCost SparseResult""".split()


def check(folder):
    if set(NAMES) != {p.stem for p in HERE.glob("*.lean") if p.name!="KernelReview.lean"}:
        raise ValueError("module list mismatch")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(folder)] + [
        str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep)
        if p and Path(p).resolve()!=HERE])

    def run(*args):
        p = subprocess.run(["lean","-s","65536","-j","1",*args], cwd=folder, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           encoding="utf8", errors="replace")
        if p.stdout:
            print(p.stdout, end="", flush=True)
        p.check_returncode()
        if "sorryAx" in p.stdout or "declaration uses" in p.stdout:
            raise ValueError("proof gap")
        return p.stdout

    for name in NAMES:
        print("Checking",name,flush=True)
        src = name+".lean"
        data = (HERE/src).read_text(encoding="utf8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", data):
            raise ValueError("review proof source "+src)
        (folder/src).write_bytes(data.encode("utf8"))
        run("-o",name+".olean",src)
    print("PASS clean build",len(NAMES),"modules",flush=True)
    tool = "KernelReview.lean"
    (folder/tool).write_bytes((HERE/tool).read_bytes())
    out = run("--run",tool,*NAMES)
    if "PASS kernel replay" not in out:
        raise ValueError("incomplete replay")


if __name__ == "__main__":
    ver = subprocess.check_output(["lean","--version"],text=True).strip()
    print(ver,flush=True)
    with TemporaryDirectory(prefix="pair-",dir=HERE) as name:
        check(Path(name))
