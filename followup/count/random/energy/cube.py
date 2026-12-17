"""Shared exact subroutines copied from cube.py for the local replay."""
from fractions import Fraction as Q

from math import comb

from pathlib import Path

def require(p, msg):
    if not p:
        raise ValueError(msg)

def mixed(h, left, right, axis=None):
    """Raw power coefficients (1-u)^(4-i) u^i, without binomial factors."""
    k = len(h)
    if axis is None:
        axis = range(k+1)
    a, b = left.numerator, left.denominator
    c, d = right.numerator, right.denominator
    knots = []
    for x in range(k+1):
        for y in range(k+1):
            w = 0
            if x < k and y < k:
                w += h[x][y]
            if x > 0 and y < k:
                w -= h[x-1][y]
            if x < k and y > 0:
                w -= h[x][y-1]
            if x > 0 and y > 0:
                w += h[x-1][y-1]
            r = a*axis[x]+b*axis[y]
            s = c*axis[x]+d*axis[y]
            knots.append((r+s, r, s, w))
    # In each open Farey interval all mesh vertices keep their order.
    knots.sort()
    prev = u = v = f = g = slope = 0
    out = [0]*5
    for index, (loc, r, s, w) in enumerate(knots):
        length, width = r-u, s-v
        require(length >= 0 and width >= 0 and (not index or loc > prev), "crossing")
        F, G = f+slope*length, g+slope*width
        require(min(F, G) >= 0, "negative chord")
        # Integrate the cube of a linear function over this offset span.
        m0 = length*(f+F)
        m1 = length*(g+G)+width*(f+F)
        m2 = width*(g+G)
        n0, n1, n2 = f*f+F*F, 2*(f*g+F*G), g*g+G*G
        out[0] += m0*n0
        out[1] += m1*n0+m0*n1
        out[2] += m2*n0+m1*n1+m0*n2
        out[3] += m2*n1+m1*n2
        out[4] += m2*n2
        prev, u, v, f, g = loc, r, s, F, G
        slope += w
    require((slope, f, g) == (0, 0, 0), "end knots")
    return out
