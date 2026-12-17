"""Replay every certificate. Pass both executables to recompute the enclosures."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
import check
import sys

ROOT = Path(__file__).resolve().parent


def execute(program, value, args):
    r=run([program,*args],cwd=ROOT,check=True,capture_output=True,text=True)
    record=(ROOT/value).read_text("ascii")
    if r.stdout!=record or r.stderr:
        raise RuntimeError("transcript mismatch in "+value)
    print(value, r.stdout.splitlines()[-1])


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("diamond", type=Path)
    parser.add_argument("chords", type=Path)
    parser.add_argument("--threads", default=4, type=int)
    a=parser.parse_args()
    if not 1<=a.threads<=64:
        parser.error("thread count must be in [1,64]")
    execute(sys.executable,"costs.txt",["-B","-S","check.py"])
    jobs=[(name,target) for name,target,*rest in check.TABLES]+[("en1",10218500)]
    for name,target in jobs:
        for cmd in ["diamond","chords"]:
            execute(str(getattr(a,cmd).resolve()),cmd+"-"+name+".txt",
                    [name+".dat",str(target),str(a.threads)])
    print("PASS arithmetic and all 16 enclosures")


if __name__=="__main__":
    main()
