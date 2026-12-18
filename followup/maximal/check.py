"""Finite checks for Maximal.tex. Python 3.10+, standard library.

These test local identities and small examples. No numerical cutoff for
the asymptotic theorem is asserted. Run with assertions enabled.
"""
from collections import Counter
from math import gcd, isqrt
from itertools import combinations


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p)+1))


def check_cap(points):
    assert len(set(points)) == len(points)
    count = 0
    for i, (u, v) in enumerate(points):
        seen = set()
        for x, y in points[i+1:]:
            a, b = x-u, y-v
            g = gcd(a, b)
            if a < 0 or (a == 0 and b < 0):
                g = -g
            d = a//g, b//g
            assert d not in seen
            seen.add(d)
            count += 1
    return count


def lifted_example(p, q, m):
    """Try both sorts of centres in one cap at modest primes."""
    assert prime(p)
    T = range(-m, m+1)
    total = []
    for t in T:
        a = 1 + (abs(t) % 2)
        assert 0 < a*q < p
        sigma = -1 if t < 0 else 1
        J = list(range(p//10, p//5+1))
        K = list(range(3*p//8, 2*p//5+1))
        A, B, D = [{(b*(i+j)) % p for i in R for j in R}
                   for R, b in [(T, a), (J, 1), (K, 1)]]
        assert not (A & B or A & D or B & D)
        for r in J:
            for x in range(p):
                if a*q*x % p not in K:
                    continue
                if t % 2:
                    i = (a*q*r+5*t) % p + p*((x+13+r*5) % p)
                    j = (r*r-3*t) % p + p*((x*x-7-11*r) % p)
                else:
                    b = r+2*sigma*p
                    i = a*q*b+p*x
                    j = b*b+p*(x*x % p)
                total.append((q*t+p*(i+10*p*p), t*t+p*(j+11*p*p)))
    pairs = check_cap(total)
    print("three-layer", p, "sites", len(total), "pairs", pairs)

def residue_tests(p):
    assert prime(p)
    # Ordered pairs on the inverse graph and the fourth-moment identity.
    n = 0
    for b in range(1, p):
        graph = [(x, b*pow(x, -1, p) % p) for x in range(1, p)]
        counts = Counter(((u+x) % p, (v+y) % p)
                         for x,y in graph for u,v in graph)
        assert sum(c*c for c in counts.values()) <= 3*(p-1)**2
        assert all(c <= 2 or i == (0,0) for i, c in counts.items())
        for a in range(p):
            y = (a*a-b) % p
            by_sum = set()
            for t, u in combinations(range(-(p//2), p//2+1), 2):
                # q=1 and first target (a,y).
                chord = (y-t*t-(a-t)*(t+u)) % p == 0
                assert chord == (((t-a)*(u-a)-b) % p == 0)
                if chord:
                    assert (t+u) % p not in by_sum
                    by_sum.add((t+u) % p)
                n += 1
    for q in range(1,p):
        diffs = {((q*(t-u)) % p, (t*t-u*u) % p)
                 for t in range(p) for u in range(p) if t != u}
        assert len(diffs) == p*(p-1)
    print("residue", p, "target-pair tests", n)


def menu_tests(p, m, q):
    """Exact circular distancing and active parallel-pair counts."""
    assert prime(p)
    A = p//(1000*m)
    choices = [A] + [A+2**i for i in range(A.bit_length())]
    assert all(32*a*q > p > 7*a*q for a in choices)
    used = Counter()
    for w in range(1000*m+1, p-1000*m):
        a = next(a for a in choices if p <= 10*(a*w % p) <= 9*p)
        z = a*w % p
        used[a] += 1
        l, r = ((p+99)//100, p//3) if 2*z <= p else ((p+5)//6, 49*p//100)
        # The representation count on an interval increases then decreases.
        for s in (z-a*(m//2), z+a*(m//2)):
            pairs = (min(r, s-l) - max(l, s-r)+1)//2
            assert 40*pairs >= p
        assert 1000*a*m <= 2*p
    print("menu", p, "tested", sum(used.values()), "labels")


def line_tests(p):
    """Compare a congruence count with direct integer enumeration."""
    # Count solutions to det((a,b), X)=k in a square.
    n = 13
    cases = 0
    for a in range(1, 8):
        for b in range(-9,10):
            if gcd(a,b) != 1:
                continue
            d = Counter(a*y - b*x for x in range(n) for y in range(n))
            for k in range(-100,101):
                count = sum((k+b*x) % a == 0 and 0 <= k+b*x < a*n
                            for x in range(n))
                assert count == d[k]
                # Grid targets translated by p times a centre vector.
                # A nonzero residue of the determinant excludes all centres.
                for u in range(-3, 4):
                    v = a*k - b*u
                    eligible = d[v//p] if v % p == 0 else 0
                    assert eligible == sum(v == p*h for h in d.elements())
                cases += 1
    print("line tests", cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for args in [(101,17,3), (211,31,4), (307,79,5)]:
        lifted_example(*args)
    for p in (5,11,19,31):
        residue_tests(p)
    menu_tests(100003, 8, 512)
    menu_tests(1000003, 25, 1600)
    line_tests(11)
    print("PASS finite checks")
