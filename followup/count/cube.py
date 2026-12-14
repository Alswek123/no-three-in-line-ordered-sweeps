"""Rational bounds for the cubic projection integral of a cell table."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys


def require(p, msg):
    if not p:
        raise ValueError(msg)


def fan(k):
    knots = sorted({Q(i, j) for j in range(1, k+1) for i in range(j+1)})
    return list(zip(knots, knots[1:]))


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


def bounds(h, level=1, scale=100000):
    k = len(h)
    require(level >= 1 and all(len(r) == k for r in h), "shape")
    require(all(h[i][j] == h[j][i] >= 0 for i in range(k) for j in range(k)),
            "need nonnegative symmetric density")
    # Divide by M^3, where M is the mean cell height.
    M = Q(sum(map(sum, h)), k*k*scale)
    Z = 4*k**4*scale**3*M**3
    reverse = [r[::-1] for r in h]
    lower = upper = Q()
    count = 0
    end = None
    for left, right in fan(k):
        step = (right-left)/level
        for i in range(level):
            l, r = left+i*step, left+(i+1)*step
            a, b, c, d = l.numerator, l.denominator, r.numerator, r.denominator
            # Transposition duplicates the two slope signs.
            q = [2*(x+y) for x, y in zip(mixed(h, l, r), mixed(reverse, l, r))]
            t = [comb(3,j)*a**(3-j)*c**j for j in range(4)]
            A = [b*x for x in t]+[0]
            B = [0]+[d*x for x in t]
            start = 0 if a else 3
            lo = Q(q[start], A[start])
            hi = Q(q[4], B[4])
            require(end is None or lo == end, "broken endpoint")
            end = hi
            errs = []
            for x, y, z in zip(A, B, q):
                if not x+y:
                    require(z == 0, "zero slope limit")
                else:
                    errs.append((z-x*lo-y*hi)/(x+y))
            lower += step*((lo+hi)/2+min(errs))
            upper += step*((lo+hi)/2+max(errs))
            count += 1
    return lower/Z, upper/Z, count


def run(p, level):
    data = list(map(int, Path(p).read_bytes().split()))
    k = data[0]
    h = [data[1+i*k:1+(i+1)*k] for i in range(k)]
    a, b, count = bounds(h, level)
    S = 10**9
    print(Path(p).name, "intervals", count, "integral divided by mass cubed, times 10^9",
          a*S//1, -(-b*S//1), flush=True)
    return a, b


if __name__ == "__main__":
    for n in [1, 2, 4]:
        require(bounds([[1]*n]*n)[:2] == (Q(3), Q(3)), "uniform control")
    print("PASS uniform controls")
    for path in sys.argv[2:]:
        run(path, int(sys.argv[1]))
