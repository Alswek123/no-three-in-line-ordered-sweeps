"""Small exact checks for Secants.tex. Run with Python 3.10+ and assertions."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, comb
from random import Random

if not __debug__:
    raise SystemExit("Please enable assertions.")


def det(x, y):
    return x[0]*y[1]-x[1]*y[0]


def norm(x):
    return max(map(abs, x))


def primitive(x):
    g = gcd(*x)
    return x[0]//g, x[1]//g


def test_parabola(q):
    phi = lambda d: sum(gcd(i, d) == 1 for i in range(1, d+1))
    r = sum(F(phi(d), d) for d in range(1, q+1) if q % d == 0)
    assert q*r == sum(gcd(q, d) for d in range(q))
    if q == 30:
        assert r == F(9, 2)
    star = [F(0)]*q
    hist = Counter()
    pairs = []
    for u, v in combinations(range(1, q+1), 2):
        h = norm(primitive((q*(v-u), v*v-u*u)))
        assert h*gcd(q, u+v) == max(q, u+v)
        hist[h] += 1
        pairs.append((u, v, u+v, u*v))
        star[u-1] += F(1, h)
        star[v-1] += F(1, h)
    assert (r-1)/2 <= min(star) and max(star) <= r
    assert sum(hist.values()) == comb(q, 2)
    b = max(F(sum(m for d, m in hist.items() if d <= h), h) for h in hist)
    en = sum(F(m, h) for h, m in hist.items())
    assert 2*en == sum(star)
    assert en <= 2*(1+(2*q-1).bit_length())*b
    # Direct 2-by-2 linear system and the factored congruence.
    count = 0
    for (t, u, s, z), (v, w, h, zz) in combinations(pairs, 2):
        if s == h:
            assert z != zz
            continue
        det0 = q*(s-h)
        integral = q*q*(z-zz) % det0 == 0 and q*(h*z-s*zz) % det0 == 0
        D = abs(s-h)//gcd(q, s, h)
        assert integral == ((t-v)*(s-t-v) % D == 0)
        count += 1
    return count


def test_map(k, u, v):
    d = abs(det(u, v))
    if not d:
        return False
    assert gcd(*u, *v) == 1
    V = primitive(v)
    D = abs(det(u, V))
    slopes = {}
    reps = {}
    for s in range(3, 2*k):
        z = u[0]+s*v[0], u[1]+s*v[1]
        g, w = gcd(*z), primitive(z)
        assert d % g == 0 and D == g*abs(det(w, V))
        assert s % g == reps.setdefault(g, s % g)
        for ww, cc in slopes.values():
            assert det(w, ww) != 0 and det(w, ww) % gcd(D//g, cc) == 0
        slopes[s] = w, D//g
    h = sorted(norm(a) for a, _ in slopes.values())[2]
    assert norm(u) <= 24*k*k*h**3 and norm(v) <= 12*k*h**3
    return True


if __name__ == "__main__":
    pairs = sum(test_parabola(q) for q in range(2, 37))
    print("Intersection tests for distinct slopes", pairs)
    rng = Random(20261218)
    total = 0
    for _ in range(2400):
        a = tuple(rng.randrange(-1000, 1001) for _ in range(4))
        if gcd(*a) == 1:
            total += test_map(rng.randrange(4, 45), a[:2], a[2:])
    print("Nondegenerate affine maps", total)
    assert all((i+1)**2 <= comb(i+3, 3) for i in range(100))
    print("PASS finite arithmetic. The asymptotic proofs are in Secants.tex.")
