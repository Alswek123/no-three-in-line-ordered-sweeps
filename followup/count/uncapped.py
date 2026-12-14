"""Rational upper bound on the uncapped cubic energy, using graded cells."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from hashlib import sha256
from cube import mixed, require


def load_table(path):
    table = [list(map(int, line.split())) for line in Path(path).read_bytes().splitlines()]
    axis, h = table[0], table[1:]
    k, m = len(h), axis[-1]
    require(k > 0 and len(axis) == k+1 and axis[0] == 0, "axis")
    require(all(len(row) == k for row in h), "cells")
    require(all(a+b == m for a, b in zip(axis, reversed(axis))), "symmetric knots")
    delta = [b-a for a, b in zip(axis, axis[1:])]
    require(min(delta) > 0, "sorted")
    require(all(h[i][j] == h[j][i] == h[i][-1-j] >= 0 for i in range(k)
                for j in range(k)), "D4")
    mass = sum(delta[i]*delta[j]*h[i][j] for i in range(k) for j in range(k))
    require(mass > 0, "zero mass")
    return axis, h, Q(mass, m*m)


def slopes(axis):
    gap = {x-y for x in axis for y in axis if y < x}
    return sorted({Q(a,b) for a in gap for b in gap if a < b} | {Q(),Q(1)})


def enclose(path):
    axis, h, mean = load_table(path)
    # mixed() is the raw numerator for one chart. All four coincide,
    # cancelling the factor 1/4 from the integral of a linear cube.
    norm = axis[-1]**4 * mean**3
    cuts = slopes(axis)
    print(Path(path).name, len(h), "cells per side,", len(cuts)-1, "slope intervals",
          flush=True)
    lower = upper = 0
    unit = 10**17
    end = None
    for l, r in zip(cuts,cuts[1:]):
        q = mixed(h,l,r,axis)
        a,b,c,d = l.numerator,l.denominator,r.numerator,r.denominator
        t = [comb(3,i)*a**(3-i)*c**i for i in range(4)]
        A = [b*x for x in t]+[0]
        B = [0]+[d*x for x in t]
        first = 0 if a else 3
        lo,hi = Q(q[first],A[first]),Q(q[4],B[4])
        require(end is None or end == lo, "matching endpoints")
        end = hi
        errors = []
        for x,y,z in zip(A,B,q):
            if x+y:
                errors.append((z-x*lo-y*hi)/(x+y))
            else:
                require(z == 0, "zero-slope limit")
        s = (r-l)*unit/norm
        lower += (s*((lo+hi)/2+min(errors)))//1
        upper -= (-s*((lo+hi)/2+max(errors)))//1
    print(lower, upper, "divided by", unit, flush=True)
    return Q(lower,unit),Q(upper,unit)


if __name__ == "__main__":
    path = Path(__file__).with_suffix(".dat")
    digest = sha256(path.read_bytes().replace(b"\r\n",b"\n")).hexdigest()
    require(digest == "1b72685175cbcca4febe45ceeb21e64643ce304494353d89dc6583de24d7fad1",
            "unexpected cell table")
    lower, upper = enclose(path)
    require(0 < lower <= upper < Q(25829736,10**7), "insufficient enclosure")
    print("PASS I_* < 2.5829736")
