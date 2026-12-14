"""Exact local audit for the periodic integer cut. Standard library, no sampling.

Every nonempty closed quadratic cell is checked at vertices, edge critical
points and isolated interior stationary points. The proof in periodic.md
also gives direct inequalities.
"""
from itertools import combinations, product
from integer_gap import (K, Z, ONE, P, Q, linear_A, linear_B, Aknots, Bknots,
                         alpha, gamma, vL, delta, p, g, h, value, require)
from quadrature import ell, jump, kappa

j, b, a, T = jump, ell-g, h/2, 1/kappa


def phi_piece(r, short):
    return j*r - (r*r if short else (r*r+a*a)/2)


def floor_field(z):
    t = 1
    while z >= t or z < -t:
        t *= 2
    left, right = -t, t
    while left+1 < right:
        mid = (left+right)//2
        if mid <= z:
            left = mid
        else:
            right = mid
    return left


def phi(t):
    r = t-delta*floor_field(t/delta)
    return phi_piece(r, r <= a)


def inside(walls, x, y):
    return all(u*x+v*y <= c for u, v, c in walls)


def vertices(walls):
    pts = set()
    for (u, v, c), (w, z, d) in combinations(walls, 2):
        det = u*z-w*v
        if det != 0:
            x, y = (c*z-v*d)/det, (u*d-c*w)/det
            if inside(walls, x, y):
                pts.add((x, y))
    return pts


def audit(f, walls, tag):
    pts = vertices(walls)
    if not pts:
        return 0
    for x, y in pts:
        require(f(x, y) >= 0, ("vertex", tag, x, y))
    for (x, y), (s, t) in combinations(pts, 2):
        r, z = f(x, y), f(s, t)
        A = 2*(r+z-2*f((x+s)/2, (y+t)/2))
        B = z-r-A
        if A > 0 and -2*A < B < 0:
            require(4*A*r >= B*B, ("edge", tag))
    z = f(Z, Z)
    X = (f(ONE, Z)-f(-ONE, Z))/2
    Y = (f(Z, ONE)-f(Z, -ONE))/2
    xx = f(ONE, Z)+f(-ONE, Z)-2*z
    yy = f(Z, ONE)+f(Z, -ONE)-2*z
    xy = f(ONE, ONE)-f(ONE, Z)-f(Z, ONE)+z
    det = xx*yy-xy*xy
    if det != 0:
        x, y = (xy*Y-yy*X)/det, (xy*X-xx*Y)/det
        if inside(walls, x, y):
            require(f(x, y) >= 0, ("stationary", tag, x, y))
    return 1


def interval(u, v, k, lo, hi):
    return [(u, v, hi-k), (-u, -v, k-lo)]


def split(walls, cost, phase, tag):
    pts = vertices(walls)
    if not pts:
        return 0
    k = phase(Z, Z)
    u, v = phase(ONE, Z)-k, phase(Z, ONE)-k
    levels = [floor_field(phase(x, y)/delta) for x, y in pts]
    count = 0
    for m in range(min(levels)-1, max(levels)+1):
        for short, lo, hi in ((True, Z, a), (False, a, delta)):
            strip = interval(u, v, k-m*delta, lo, hi)
            def F(x, y):
                return cost(x, y)-phi_piece(phase(x, y)-m*delta, short)
            count += audit(F, walls+strip, (tag, m, short))
    require(count > 0, ("partition", tag))
    return count


def site(idx):
    # x, z are diagonal arguments. The axial arguments are x+z-1, 1+x-z.
    walls = [(ONE, -ONE, Z), (Z, ONE, ONE), (-ONE, -ONE, -ONE)]
    args = ((ONE, Z, Z), (Z, ONE, Z), (ONE, ONE, -ONE), (ONE, -ONE, ONE))
    for (u, v, k), cuts, i in zip(args, (Aknots, Aknots, Bknots, Bknots), idx):
        walls += interval(u, v, k, cuts[i], cuts[i+1])

    def total(A, B, x, z):
        i, l, s, t = idx
        return (value(A[i], x)+value(A[l], z)
                + value(B[s], x+z-1)+value(B[t], 1+x-z))

    return split(walls, lambda x, z: T*(total(P, Q, x, z)-1),
                 lambda x, z: vL-total(linear_A, linear_B, x, z), idx)


def holes():
    count = 0
    for polys, deriv, cuts in ((P, linear_A, Aknots), (Q, linear_B, Bknots)):
        for i in range(4):
            walls = interval(ONE, Z, Z, cuts[i], cuts[i+1])+interval(Z, ONE, Z, Z, Z)
            count += split(walls, lambda x, _: T*value(polys[i], x),
                           lambda x, _: -value(deriv[i], x), ("hole", i))
    return count


def subadditivity():
    count = 0
    pieces = ((True, Z, a), (False, a, delta))
    for (i, lo, hi), (l, L, H) in product(pieces, repeat=2):
        walls = interval(ONE, Z, Z, lo, hi)+interval(Z, ONE, Z, L, H)
        count += split(walls, lambda x, y: phi_piece(x, i)+phi_piece(y, l),
                       lambda x, y: x+y, ("sum", i, l))
    return count


def bounds():
    require(j+b == delta and j*j-b*b == a*a and 0 < 2*a < j, "knots")
    require(phi_piece(delta, False) == 0 and phi(j) == b*b/2, "peak")
    require(0 < vL and 0 < T-b*vL and j > b > 0, "increasing inverse")
    require(K(2)*b < 2*ell-Aknots[2]-p and T*value(P[2], Aknots[2]) > b,
            "diagonal hole")
    require(K(65)/100 < T-b*vL, "inverse")
    require(T*(value(P[3], g)+value(P[3], (1+g)/2)-1) > K(29)/1000 > b*b/2,
            "expensive sites")
    require(104-57*alpha+17*gamma == K(0, 8) and
            108*alpha+10*gamma-208 == K(-192, 0, 8), "independent frequencies")
    mean = (j*delta*delta/2-delta*delta*delta/6-a*a*delta/2+a*a*a/3)/(delta*T)
    peak = b*b/(2*T)
    for label, x, n in (("mean", mean, 2068526721353), ("peak", peak, 3132585362056)):
        scale = 10**15
        require(n < x*scale < n+1, (label, "enclosure"))
        print("PASS", label, "between", n, "and", n+1, "in units 10^-15")


if __name__ == "__main__":
    bounds()
    print("PASS subadditivity cells", subadditivity())
    print("PASS unused capacity cells", holes())
    counts = [site(i) for i in product(range(4), repeat=4)]
    require(sum(bool(t) for t in counts) == 31, "domain cells")
    print("PASS 31 nonempty basic cells, phase subdivisions", sum(counts))
