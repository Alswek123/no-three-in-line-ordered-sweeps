"""Verify the counting examples using only exact arithmetic and optional C++ replay."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys

from cube import bounds, require, run

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"mono"))
from verify import record
import capacity
import lines

# name, digest, starting angular resolution, full/single-colour, mass, I ceiling
TABLES = [
    ("g18", "2ffcb1c29657537b746aaa2cc618cda3ea3844c2577711fb4f50b1300513882e",
     1280, 1, Q(1504,1000), Q(2895,1000)),
    ("g24", "b9d4ca2fb81d7e6476e39b134d998d7b9df7492b115db58e7cbdb48ab9663f15",
     1440, 1, Q(1532,1000), Q(2987,1000)),
    ("g27", "e02c01335f28d47b394f1822c466f6eeb8ae3374e2d2e53be0827d555158513f",
     1440, 2, Q(1114,1000), Q(2922,1000)),
    ("g48", "f90f531491d575307f135f78461485d4538ee52edf72fb517aa0237b55b75e37",
     1536, 2, Q(11268,10000), Q(2965,1000)),
]


def check(row, exe=None, threads=8, level=1):
    name, digest, bins, lattice, density, ceiling = row
    p = HERE/(name+".dat")
    require(sha256(p.read_bytes().replace(b'\r\n', b'\n')).hexdigest() == digest, "hash")
    k,h,_ = capacity.read(p)
    a, b = sum(map(sum, h)), k*k*100000
    if lattice == 1:
        M, _ = capacity.check(p)
        require(M == Q(a,b), "mass")
        factor = Q(1)
    else:
        _, _, _, M, _, _ = lines.check(p)
        factor = lines.D**2/2
    require(M > density, "density")
    lo, hi = run(p, level)
    require(0 < lo <= hi < ceiling < 3, "projection integral")
    print("PASS density >", density, "I <", ceiling)
    record(p, k, a, b, 8, bins, factor, exe, threads)


def controls():
    for k in (1,2,4):
        require(bounds([[1]*k]*k)[:2] == (Q(3),Q(3)), "uniform control")
    print("PASS constant density I=3 on the three control meshes")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--exe", help="optional path to a fresh build of fast.cpp")
    parser.add_argument("--threads", type=int, default=8)
    parser.add_argument("--level", type=int, default=1)
    parser.add_argument("--case", choices=[r[0] for r in TABLES])
    opts = parser.parse_args()
    controls()
    for row in TABLES:
        if not opts.case or opts.case == row[0]:
            check(row, opts.exe, opts.threads, opts.level)
