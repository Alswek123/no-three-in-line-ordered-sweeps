"""Verify the complete terminal-point obstruction. Standard library only. See README.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re
import subprocess

D = 10**6
S = 10**7
ANGULAR = F(9069, 5000)   # strictly above pi/sqrt(3)
CORE = ((0, 910000, 0, 910000), (910000, D, 220000, D))
UNIVERSE = (0, D, 0, D)


def check(test, context):
    if not test:
        raise ValueError(context)


def norm_ceiling(h, k):
    if not k:
        return 0
    sq = sum(a*a + a*b + b*b for a, b in zip(h, h[1:]+h[:1]))
    u = isqrt(sq // (3*k)) + 1
    check(3*k*u*u > sq, "root")
    return u


def integral(h):
    return F(2*sum(h)-h[0]-h[-1], 2*(len(h)-1))


def decode(lineno, raw):
    check(re.fullmatch(rb'[0-9]+(?: [0-9]+)*', raw), lineno)
    record = tuple(map(int, raw.split()))
    k, b, r, a0, b0, *rest = record
    check((a0, b0) == (910000, 220000), lineno)
    check(1 <= k <= 32 and 0 <= b <= 32 and 1 <= r <= 32, lineno)
    p, q = tuple(rest[:4]), tuple(rest[4:8])
    for rect in (p, q):
        check(all(0 <= u <= v <= D for u, v in zip(rect[::2], rect[1::2])), lineno)
    check(b or q == (0, 0, 0, 0), lineno)
    goal = rest[8]
    check(0 < goal <= 10**9, lineno)
    h = rest[9:]
    check(len(h) == 4*(k+b) + 2*(r+1), lineno)
    check(all(0 <= a <= 10*S for a in h), lineno)
    check(min(h[:4*(k+b)]) > 0, lineno)
    g1, g2 = h[:4*k], h[4*k:4*(k+b)]
    A, B = h[-2*(r+1):-(r+1)], h[-(r+1):]
    cost = norm_ceiling(g1, k) + norm_ceiling(g2, b)
    check(cost <= S, lineno)
    cap = 4*(ANGULAR*cost + 2*integral(A) + 4*integral(B))/goal
    check(cap < F(319, 200), ("price inequality", lineno, cap))
    return p, q if b else None, cap


def cells(entries, domain):
    """Yield the open 2D cells meeting x>y in positive area and covering records."""
    hits = 0
    for axis in (0, 2):
        check(domain[axis] < domain[axis+1], domain)
    def endpoints(group, axis):
        lo, hi = domain[axis:axis+2]
        ends = sorted({lo, hi} | {t for rec, _ in group
                                 for t in rec[axis:axis+2] if lo < t < hi})
        return zip(ends, ends[1:])

    for x, X in endpoints(entries, 0):
        available = [(p, q) for p, q in entries if p[0] <= x and X <= p[1]]
        for y, Y in endpoints(available, 2):
            if X <= y:
                continue
            hits += 1
            relevant = [q for p, q in available if p[2] <= y and Y <= p[3]]
            check(relevant, ("uncovered", domain, x, X, y, Y))
            yield relevant
    check(hits, ("empty domain", domain))


def cover(decoded):
    pcount = qcount = 0
    for choices in cells([(p, q) for p, q, _ in decoded], UNIVERSE):
        pcount += 1
        if None in choices:
            continue
        for region in CORE:
            qcount += sum(1 for _ in cells([(q, True) for q in choices], region))
    return pcount, qcount


def run():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--exe", type=Path, help="compiled certify.cpp")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--metadata-only", action="store_true")
    ap.add_argument("--data", type=Path, default=Path(__file__).with_name("tests.dat"))
    args = ap.parse_args()
    check(args.jobs > 0, "jobs")
    check(3*ANGULAR**2 > F(355, 113)**2, "pi bound")
    raw = args.data.read_bytes().splitlines()
    items = [decode(i, v) for i, v in enumerate(raw, 1)]
    p, q = cover(items)
    singles = sum(z is None for _, z, _ in items)
    print("records", len(items), "single", singles, "paired", len(items)-singles)
    print("coverage", p, "first cells", q, "second cells")
    cap = max(v for _, _, v in items)
    print("upper bound", cap, "at record", 1+next(i for i, t in enumerate(items) if t[2] == cap),
          flush=True)
    if args.metadata_only:
        print("Metadata only. Pointwise inequalities have not been checked.")
        return
    check(args.exe, "Supply --exe for verification.")
    exe = args.exe.resolve(strict=True)

    def verify(pair):
        idx, data = pair
        r = subprocess.run([str(exe)], input=data+b"\n", capture_output=True)
        m = re.fullmatch(rb'PASS ([1-9][0-9]*) ([1-9][0-9]*)\r?\n', r.stdout)
        check(r.returncode == 0 and m and not r.stderr,
              ("pointwise verification", idx, r.returncode, r.stdout[:256], r.stderr[:256]))
        return int(m[1]), int(m[2])

    total = trials = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for i, (nodes, n) in enumerate(pool.map(verify, enumerate(raw, 1)), 1):
            total += nodes
            trials += n
            if i % 20 == 0:
                print("checked", i, "of", len(items), flush=True)
    print("PASS", len(items), "tests", total, "source boxes", trials, "pivot evaluations")


if __name__ == "__main__":
    run()
