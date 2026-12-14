"""Exact checks for the two-sector integrality obstruction. Standard library.

Run quadrature.py as well for the analytic midpoint estimate and its constants.
The search over small sizes uses only unimodularity and rational enclosures.
"""
from itertools import combinations, product
from quadrature import (K, Z, P, Q, Aknots, Bknots, alpha, p, m, h, g,
                        inspect, require, value, bill, price_data)

ONE = K(1)
theta = 1-p
beta = theta-m
a0 = 1-g
c, d = Aknots[2:4]
linear_A = [(Z, Z, Z), (Z, K(2), -2*p), (Z, ONE, c-2*p), (Z, Z, c+d-2*p)]
linear_B = [(Z, -ONE, g)]*3 + [(Z, Z, Z)]
vQ = 3*theta-2*a0
vL = 4*theta-2*beta-a0
delta = vL-vQ
T = 2*(g*g+2*theta*theta-beta*beta-m*m)
gamma = 4*m


def data():
    price_data()
    require(theta == alpha/2 and beta == 1-c and m == 1-d, "knots")
    require(T == vL*alpha-delta*gamma, "second bill")
    require(0 < vL < 2 and delta == p-h and 220*delta > 32, "stability")
    require(4*(inspect(linear_A, Aknots)+inspect(linear_B, Bknots)) == T,
            "second integral")
    require(alpha == K(656, -40, 68, 1203) and gamma == K(-1720, 144, 76, 401),
            "generators")
    require(104-57*alpha+17*gamma == K(0, 8), "w")
    require(108*alpha+10*gamma-208 == K(-192, 0, 8), "w squared")
    require(702*(108*3//2+27*220)*(450*3//2+92*220) < 320000**2, "norm bound")
    require(K(554)/1000+K(327)/(100*72) < K(3)/5, "large costs")
    require(320000**2 < 2**38 and K(1)/320000-K(1)/2**19 > K(1)/10**6,
            "large margin")
    print("PASS second integral, generator identities and large-size constants")


def perturb(polys, linear, sign):
    return [tuple(x+sign*y/30 for x, y in zip(row, step))
            for row, step in zip(polys, linear)]


def sector(A, B, idx, first, target):
    # Triangle 0 <= y <= x, x+y <= 1. Four scalar arguments
    # x, 1-y, x+y, x-y. Add one more half-plane for the sector.
    walls = [(Z, -ONE, Z), (-ONE, ONE, Z), (ONE, ONE, ONE)]
    walls.append((ONE, ONE, theta) if first else (-ONE, -ONE, -theta))
    for (a, b, k), cuts, i in zip([(ONE, Z, Z), (Z, -ONE, ONE),
                                   (ONE, ONE, Z), (ONE, -ONE, Z)],
                                  [Aknots, Aknots, Bknots, Bknots], idx):
        walls.extend([(a, b, cuts[i+1]-k), (-a, -b, k-cuts[i])])

    def inside(x, y):
        return all(a*x+b*y <= k for a, b, k in walls)

    pts = set()
    for (a, b, k), (u, v, l) in combinations(walls, 2):
        det = a*v-b*u
        if det != 0:
            x, y = (k*v-b*l)/det, (a*l-k*u)/det
            if inside(x, y):
                pts.add((x, y))
    if not pts:
        return False

    def F(x, y):
        i, j, k, l = idx
        return (value(A[i], x) + value(A[j], 1-y)
                + value(B[k], x+y) + value(B[l], x-y) - target)

    for x, y in pts:
        require(F(x, y) >= 0, ("vertex", first, idx))
    for (x, y), (u, v) in combinations(pts, 2):
        f, r, s = F(x, y), F(u, v), F((x+u)/2, (y+v)/2)
        a = 2*(f+r-2*s)
        b = r-f-a
        if a > 0 and -2*a < b < 0:
            require(4*a*f >= b*b, ("edge", first, idx))

    base = F(Z, Z)
    X, Y = (F(ONE, Z)-F(-ONE, Z))/2, (F(Z, ONE)-F(Z, -ONE))/2
    xx = F(ONE, Z)+F(-ONE, Z)-2*base
    yy = F(Z, ONE)+F(Z, -ONE)-2*base
    xy = F(ONE, ONE)-F(ONE, Z)-F(Z, ONE)+base
    det = xx*yy-xy*xy
    if det != 0:
        x, y = (xy*Y-yy*X)/det, (xy*X-xx*Y)/det
        if inside(x, y):
            require(F(x, y) >= 0, ("stationary", first, idx))
    return True


def sectors():
    for sign in (-1, 1):
        A, B = perturb(P, linear_A, sign), perturb(Q, linear_B, sign)
        inspect(A, Aknots)
        inspect(B, Bknots)
        for first, v in ((True, vQ), (False, vL)):
            target = 1+sign*v/30
            count = sum(sector(A, B, idx, first, target)
                        for idx in product(range(4), repeat=4))
            require(count == (23 if first else 15), "sector count")
            print("PASS sign", sign, "sector", "Q" if first else "L", "cells", count)


def below(x):
    require(x >= 0, "floor domain")
    lo, hi = 0, 1
    while hi <= x:
        lo, hi = hi, hi*2
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid <= x:
            lo = mid
        else:
            hi = mid
    return lo


def charge(n, r, polys, cuts):
    # Positive and negative numerators, with the possible centre counted once.
    parity = r % 2
    acc = Z
    low = 0
    for j, (a, b, c0) in enumerate(polys):
        high = below(n*cuts[j+1])
        t = low+((n-parity-low) % 2)
        k = max(0, (high-t)//2+1)
        s1 = k*(t+k-1)
        s2 = k*t*t+2*t*k*(k-1)+2*k*(k-1)*(2*k-1)//3
        acc += a*s2/(n*n)+b*s1/n+c0*k
        low = high+1
    return 2*acc-(value(polys[3], ONE) if parity == 0 else Z)


def fast_bill(n, e):
    return (4*charge(n, 1-n, Q, Bknots) + 2*charge(n, e, P, Aknots)
            + 2*charge(n, e+1-n, P, Aknots))


def bases():
    # Only determinant +-1 and explicit box sizes matter.
    x = alpha
    a, b, c0, d0 = 0, 1, 1, 0
    while True:
        r = below(x)
        a, b, c0, d0 = c0, d0, a+c0*r, b+d0*r
        require(abs(a*d0-b*c0) == 1, "basis determinant")
        yield a, b, c0, d0
        x = 1/(x-r)


def band():
    for n in range(2, 72):
        for e in (0, 1):
            cost = fast_bill(n, e)
            require(cost == bill(n, e), ("sum check", n, e))
            if (n, e) != (5, 1):
                require(n*(cost-n*alpha) < K(3)/5, ("small size", n, e))
    print("PASS direct price sums for both colours on 2 through 71")
    it = bases()
    a, b, c0, d0 = next(it)
    checks, hits = 0, []
    for j in range(38):
        L = 2**j
        while d0 < L:
            a, b, c0, d0 = next(it)

        def bound(u, v):
            diff = alpha*v-u
            if diff < 0:
                diff = -diff
            return below(2*L*diff+K(3*v)/(5*L))

        x, y = bound(c0, d0), bound(a, b)
        for u, v in product(range(-x, x+1), range(-y, y+1)):
            checks += 1
            n, k = b*u+d0*v, a*u+c0*v
            if not L <= n < 2*L:
                continue
            diff = n*alpha-k
            if not -3 <= 5*n*diff <= 3:
                continue
            hits.append((n, k))
            if n == 1:
                continue
            if diff > 0 and 10**12*n*diff*diff > 1:
                continue
            for e in (0, 1):
                if (n, e, k) != (5, 1, 8):
                    require(fast_bill(n, e) < k, ("unresolved", n, e, k))
            print("price test", n, k)
    require(5*2**19 < 3*10**6, "band width")
    print("PASS dyadic enumeration", checks, "coefficient pairs", len(hits), "near pairs")
    print("PASS integer gap, except the specified board and colour")


if __name__ == "__main__":
    data()
    sectors()
    band()
