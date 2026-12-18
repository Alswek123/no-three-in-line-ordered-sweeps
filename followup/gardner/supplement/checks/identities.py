"""Exact tests of the algebra in Sections 7.3, 18, 19 and 20.7. Run without -O."""
from collections import Counter
from itertools import product


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def witness(count):
    # Small formal parameters. The determinant identities are unconditional.
    # The arrays are not required to be large enough to realize the sieve.
    q, p, r = 5, 7, 3
    for ex, ey in [(5, 2), (5, -1), (1, 0), (1, 1)]:
        for t, v in product((-2, 0, 1, 3), range(-3, 5)):
            for a, b in product((-3, 0, 3), range(-2, 3)):
                if (a, b) == (0, 0):
                    continue
                rt = q*q*b - 2*t*q*a + p*a*a
                assert rt
                alpha, gamma = p*a-q*t, p*b-t*t
                l, z = q*v+alpha, v*v+gamma
                f, h = ex*z-ey*l, ex*(q*v-alpha)-q*q*ey
                assert q*q*f == l*h+ex*p*rt
                # w is a difference of sites with a common parameter.
                for ax, ay in product((-3, 0, 3), range(-3, 4)):
                    wx, wy = p*ax, p*ay
                    c = det((ex, ey), (wx, wy))
                    if c == 0:
                        continue
                    solutions = []
                    for j in range(-2, 3):
                        x, y = wx+j*p*r*ex, wy+j*p*r*ey
                        delta = det((x, y), (l, z))
                        assert x*f-c*l == ex*delta
                        assert f*(c*q*q-x*h) == c*ex*p*rt-ex*delta*h
                        count["witness_identity"] += 1
                        if delta == 0:
                            assert f and (c*ex*p*rt) % f == 0
                            solutions.append(j)
                            count["collinear"] += 1
                            if x == 0:
                                count["vertical"] += 1
                    assert len(solutions) <= 1
    assert count["vertical"] > 0


def indices(count):
    # Vary signed indices including those with the witness between endpoints.
    # Project onto an integer coordinate axis. y is common to x1 and x2.
    for g in range(1, 6):
        good = [i for i in range(-7, 8) if i not in (0, g)]
        for j1, j2 in product(good, repeat=2):
            d = j2-j1
            if not d:
                continue
            for b1, b2 in product((-4, -1, 2, 3), repeat=2):
                for y in (-31, -5, 2, 23):
                    x1, x2 = y-g*b1, y-g*b2
                    u1, u2 = x1+j1*b1, x2+j2*b2
                    if not x1*x2 or x1 == x2:
                        continue
                    a, b = x1-x2, g*x2
                    assert b*d-a*j2*(j1-g) == g*(u1*j2-u2*j1)
                    assert b+g*a == g*x1
                    count["index_identity"] += 1


def colour_products(count):
    # The two factorizations of Sections 18.2 and 18.6.
    # A zero factor is permitted in these algebraic tests.
    for g in range(1,33):
        for j in range(-38,39):
            if j in (0,g):
                continue
            for k in range(-38,39):
                if k in (0,g,j):
                    continue
                d = k-j
                count["signed_pairs"] += 1
                for p,q in ((-9,5),(1,3),(4,1),(0,1)):
                    m = q*d-p*k*(j-g)
                    assert (q-p*(j-g))*(q+p*k) == q*(q+p*g)+p*m
                    m = q*j*(k-g)-p*g
                    assert (q*j+p)*(q*(k-g)-p) == q*m+p*(q*d-p)
                    count["factorization_checks"] += 2


def balances(count):
    # For Sections 18.1-6 let a=log_Y(eta), j=log_Y(J).
    # Check affine comparisons at the vertices of the regime diagram.
    from fractions import Fraction as F
    from itertools import combinations
    lines = [(1,0,8),(1,0,10),(0,1,0),(-1,1,-2),(-6,10,9),(-1,5,0),(-3,10,0)]
    vertices = set()
    for (p,q,c),(r,s,d) in combinations(lines,2):
        h = p*s-q*r
        if h == 0:
            continue
        a,j = F(c*s-q*d,h),F(p*d-c*r,h)
        if 8 <= a <= 10 and 0 <= j <= a-2:
            vertices.add((a,j))
    for a,j in sorted(vertices):
        if j >= 3*a/5+F(9,10):
            # R=Y^11. Two bounds for stars.
            assert F(11,4)+a/2-5*j/6 <= 2
            assert F(11,4)+(j-a)/2 <= 2
            assert 2*(a+j)/3-11 <= 1
            assert -a/3-11+2*j <= F(5,3)
            count["large_vertices"] += 1
        if j <= 3*a/5+F(9,10) or a == 8:
            assert j <= F(69,10) and 3*j/2 <= 11
            assert 7*a/6-F(33,4)-3*j/2 < 4
            assert a/6-F(33,4)+3*j/2 < 4
            assert 7*a/6-22+j/2 < 4
            assert a/6-22+7*j/2 < 4
            assert j-F(11,2) <= F(7,5)
            if j <= a/5:
                assert j/2 <= 1
            if j >= a/5:
                assert (a-j)/2-F(41,20) <= 2
            if j >= 3*a/10:
                assert a/2-j <= 2 and a/2 <= 5
                assert j/2-a/4 <= 1
                count["medium_vertices"] += 1
            if a/5 <= j <= 3*a/10:
                assert (a-j)/4-1 <= 1 and (j-1)/2 <= 1
                assert 3*j-a <= -F(4,5)
                count["small_vertices"] += 1
        count["scale_vertices"] += 1
    assert min(count[k] for k in ("large_vertices","small_vertices","medium_vertices")) >= 3
    # Compare the alternatives in D with the last term of (33).
    assert F(8,17)*(3-F(7,8)) == 1
    assert F(9,17)*(3-F(7,8)) == F(9,8)
    assert F(11,21)*(3-F(12,11)) == 1
    for t in (F(0), F(1,10), F(2,19)):
        assert 1+3*t/2 <= 2*min((9+8*t)/17,11*(1+t)/21)
    t = F(2,19)
    assert (9+8*t)/17 == 11*(1+t)/21
    t = F(3,20)
    assert (9+8*t)/17 == F(1,2)+2*t/3
    # The margins actually allow a fixed increase of 10^(-8) for Section 20.7.
    for u in (150503710,150503711):
        sigma = F(u,10**8)*F(360,541)
        j = F(12678736196647,3865470566400)
        eps = F(1,10**9)
        assert sigma*F(119,60) < 2-3*eps
        assert 3*sigma**2*j/F(314159265,10**8)**2 < 1-3*eps
        count["sweep_scales"] += 1

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    counts = Counter()
    witness(counts)
    indices(counts)
    colour_products(counts)
    balances(counts)
    print("PASS", dict(counts))
