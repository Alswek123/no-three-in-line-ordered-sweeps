"""Shared exact subroutines copied from ceiling.py for the local replay."""
from fractions import Fraction as Q

from math import comb, lcm, isqrt

from pathlib import Path

def power(row):
    # Convert sum row[i] T_{2i}(x) to powers, preserving the common denominator.
    n = 2 * (len(row) - 1)
    a, b = [1]+[0]*n, [0, 1]+[0]*(n-1)
    z = [row[0]]+[0]*n
    for r in range(2,n+1):
        a, b = b, [p-q for p,q in zip([0]+[2*t for t in b[:-1]],a)]
        if r%2 == 0:
            z = [p+row[r//2]*q for p,q in zip(z,b)]
    return z

def bernstein(poly, den):
    n = len(poly)-1
    D = lcm(*(comb(n,r) for r in range(n+1)))
    x = [poly[r]*(D//comb(n,r)) for r in range(n+1)]
    return [sum(comb(i,r)*x[r] for r in range(i+1)) for i in range(n+1)], den*D

def refine(b, steps):
    # Midpoint subdivision, with a factor 2^n on the new denominator.
    if steps == 0:
        yield b
        return
    n = len(b)-1
    l, r = [], []
    for i in range(n+1):
        l.append(b[0] << (n-i))
        r.append(b[-1] << (n-i))
        b = [x+y for x,y in zip(b,b[1:])]
    yield from refine(l,steps-1)
    yield from refine(r[::-1],steps-1)
