"""Independent finite checks of the incidences in Incidence.pdf.
Uses only Python's standard library. All comparisons are exact.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd
from random import Random


def check(test):
    if not test:
        raise ArithmeticError("check failed")


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def coeffs(n):
    """Multiplicative coefficients and R(n)."""
    c = {1: 1}
    r = F(1)
    h = n
    for p in range(2, n + 1):
        if h % p:
            continue
        r *= F(p+1, p)
        b = {1: 1}
        j = 1
        while h % p == 0:
            j *= p
            h //= p
            b[j] = j - (j//p if h % p == 0 else 0)
        c = {d*i: a*v for d, a in c.items() for i, v in b.items()}
    check(sorted(c) == divisors(n))
    check(all(0 < c[d] <= d for d in c))
    check(sum(F(v, d*d) for d, v in c.items()) == r)
    check(sum(c.values()) == n*r)
    return c, r


def orbit(m, n, x, y):
    return frozenset(((i*x) % m, (i*y) % n) for i in range(m))


def check_mult(n):
    """Direct enumeration by generators, then quotient by equality of subgroups."""
    c, r = coeffs(n)
    xy = list(product(range(n), repeat=2))
    lines = {orbit(n, n, x, y) for x, y in xy if gcd(x, y, n) == 1}
    check(len(lines) == n*r)
    counts = dict.fromkeys(xy, 0)
    for line in lines:
        check(len(line) == n)
        for v in line:
            counts[v] += 1
    for x, y in xy:
        check(counts[x, y] == sum(v for d, v in c.items() if x % d == y % d == 0))
    return len(xy)


@lru_cache(None)
def cyclic(m, n):
    """Include every generator, even nonprimitive. Here n divides m."""
    check(m % n == 0)
    return {orbit(m, n, x, y) for x, y in product(range(m), range(n))}


def bad(m, n, points):
    """Count by label, allowing repeated residues."""
    out = set()
    for i, (x, y) in enumerate(points):
        groups = [((u-x) % m, (v-y) % n) for u, v in points]
        for line in cyclic(m, n):
            hits = [j for j, v in enumerate(groups) if j != i and v in line]
            if len(hits) >= 2:
                out.update((i, j) for j in hits)
    return out


def chart_counts(p, a, k):
    b = p**a
    m = b*p**k
    ga = [(1, t) for t in range(b)]
    gb = [(p**l, t) for l in range(1, k)
          for t in range(b) if t % p] + [(p**k*t, 1) for t in range(b)]
    check(len(gb) <= k*b)
    def calc(g):
        cnt = {(x, y): 0 for x in range(m) for y in range(b)}
        for u, v in g:
            for w in orbit(m, b, u, v):
                cnt[w] += 1
        return cnt
    A, B = calc(ga), calc(gb)
    for (x, y), r in A.items():
        z = gcd(x, y, b)
        check(r + B[x, y] >= z)
        if z == b or x % (z*p):
            check(r >= z)
        for J in range(1, a+4):
            w = blend(p, a, J, x, y)
            check(0 <= w <= p**(J-1))
            check(w <= r + F(2, J)*(r+B[x, y]))
    return len(A)


def blend(p, a, J, x, y):
    def step(t):
        v = 0
        for j in range(t + 1):
            z = p**j
            if x % z == y % z == 0 and (j == t or x % (p*z)):
                v += z
        return v
    return step(a) if a < J else F(sum(step(t) for t in range(J)), J)


def trial(pts, p, a, k, h):
    n = p**a*h
    m = p**k*n
    N = len(pts)
    check(len(set(pts)) == N and h % p)
    cs, R = coeffs(h)
    delta = [(x-u, y-v) for x, y in pts for u, v in pts]
    bs = bad(n, n, pts)
    H = N + len(bs)
    cr, Rn = coeffs(n)
    check((max(N-n, 0)*Rn)**2 <= sum(F(v, d) for d, v in cr.items())**2 * H)
    br = bad(m, n, pts)
    H = N + len(br)
    for J in [1, 2, 3, 5]:
        for d in cs:
            vals = [(x, y) for x, y in delta if x % d == y % d == 0]
            check(sum(blend(p, a, J, x, y) for x, y in vals) >= len(vals))
            check(len(vals)*d*d >= N*N)
        diff = max(0, N - (1+F(2*(k+1), J))*n)
        check((diff*R)**2 <= sum(F(v, d) for d, v in cs.items())**2 * p**(J-1)*H)
    if p == 2 and k == 1:
        for e in (0, 1):
            mono = [(x, x+2*y+e) for x, y in pts]
            check(br <= bad(m, m, mono))
    return len(bs), len(br)


def main():
    print("Square direction multiplicities checked on",
          sum(check_mult(n) for n in range(1, 65)), "displacements")
    tests = [(2, a, k) for a in range(6) for k in (1, 2, 3)]
    tests += [(3, a, k) for a in range(4) for k in (1, 2)]
    tests += [(5, a, 1) for a in range(3)]
    print("Rectangular chart and weight checks on",
          sum(chart_counts(*t) for t in tests), "displacements")
    check(not bad(4, 4, [(0, 0), (2, 0), (0, 2)]))
    check(len(bad(4, 4, [(0, 0), (4, 0), (0, 2)])) == 6)
    rng = Random(2941)
    tot = [0, 0, 0]
    for p, a, k, h in [(2, 0, 1, 1), (2, 0, 1, 5), (2, 1, 1, 3),
                        (2, 2, 1, 3), (2, 2, 2, 1), (2, 3, 1, 1),
                        (3, 1, 1, 2), (3, 1, 2, 1), (5, 1, 1, 1)]:
        n = p**a*h
        m = p**k*n
        for N in [0, 1, 2, 3, n, 2*n+1, 3*n+2]:
            t = rng.sample(range(1600), N)
            pts = [(i//40 - 20, i % 40 - 20) for i in t]
            for s in [pts, pts + [(x+80*m, y) for x, y in pts[:2]]]:
                u, v = trial(s, p, a, k, h)
                tot = [tot[0]+1, tot[1]+u, tot[2]+v]
    print("Labelled tests %d, bad ordered pairs counted %d square and %d rectangular" % tuple(tot))
    print("PASS direct enumeration and exact arithmetic")


if __name__ == "__main__":
    main()
