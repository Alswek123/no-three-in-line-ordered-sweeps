"""Run the exact checks for Mesh.pdf from a clean Python installation."""

import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent


def run(folder, script, *flags):
    label = ("../" if folder != here else "") + script
    print("Checking", label, *flags, flush=True)
    subprocess.run([sys.executable, "-B", "-S", script, *flags], cwd=folder, check=True)


if __name__ == "__main__":
    for script in ("check.py", "moments.py", "profiles.py"):
        run(here.parent, script)
    for script in ("catalogue.py", "uniform5.py", "extrema.py", "moving.py"):
        run(here, script)
    run(here, "example.py", "--audit")
    print("PASS grids of all positive orders, subject to the arguments in Mesh.pdf")
