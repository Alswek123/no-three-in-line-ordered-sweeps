"""Exact finite audit for the signed 1/(3000 sqrt(n)) theorem.

Python 3.10+ standard library. Lean checks the continuous identities, the
arithmetic reduction and the finite conclusions without importing this file.
"""

from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1] / "lean"
M = 10**24
A = 1576823396873808450546493
G = 1322804259402982144544651


def form(n, k, j):
    return (19*j**3 - 61*j**2*k + 88*j**2*n - 315*j*k**2
            + 1056*j*k*n - 960*j*n**2 + 633*k**3
            - 3864*k**2*n + 7488*k*n**2 - 4608*n**3)


def norm(a, b, c):
    # Multiplication by a*w^2+b*w+c in Z[w], w^3 = 24*w-14.
    x = (c, -14*a, -14*b)
    y = (b, 24*a+c, 24*b-14*a)
    z = (a, b, 24*a+c)
    return sum(x[i]*(y[(i+1)%3]*z[(i+2)%3]-y[(i+2)%3]*z[(i+1)%3]) for i in range(3))


def algebra():
    small = list(product(range(5), repeat=3))
    assert [(n, k, j) for n, k, j in small if form(n, k, j) % 5 == 0] == [(0, 0, 0)]
    # Degree at most 3 in each variable. This grid certifies the identity.
    for n, k, j in product(range(4), repeat=3):
        assert norm(8*n, 104*n-57*k+17*j, 108*k+10*j-208*n) == -7218*form(n, k, j)
    lo = Q(57609234850545184701362045315, 10**29)
    hi = lo + Q(1, 10**29)
    f = lambda t: t**3+12*t**2+24*t-18
    assert 0 < lo < hi and f(lo) < 0 < f(hi)
    for t in (lo, hi):
        p = (411-252*t-34*t*t)/1203
        h = (342-438*t-40*t*t)/1203
        assert abs(A-M*(2-2*p)) < 1 and abs(G-M*(2-2*p-4*h)) < 1
    assert 30000*36 + 2300*6*300 + 1563*300**2 < 146000000
    assert 350*146000000 < 7218*2700**2
    assert Q(1, 2700)-Q(1, 3000) == Q(2, 54000) and 54000**2 < 2**32
    print("PASS norm index 7218, descent modulo 5, root enclosure, constants")


def candidates():
    text = (LEAN/"Bands.lean").read_text(encoding="utf8")
    data = re.findall(r"def g[0-9]+ : Band := ⟨([0-9,]+)⟩", text)
    assert len(data) == 32
    checked, hits = 0, set()
    for i, row in enumerate(data):
        L, H, T, X, a, b, c, d, R, S = map(int, row.split(","))
        assert L == 1 << i and H == 2*L and T == isqrt(H-1)+1
        assert a*d-b*c == 1
        assert 17*M <= 10*L*(X-H) and M*T <= 3000*L*(X-H)
        assert (H*abs(a*M-b*A)+abs(b)*X)//M == R
        assert (H*abs(c*M-d*A)+abs(d)*X)//M == S
        for r, s in product(range(-R, R+1), range(-S, S+1)):
            checked += 1
            n, k = d*r+b*s, c*r+a*s
            if not L <= n <= H:
                continue
            delta = A*n-M*k
            if 10*n*(delta+n) < -17*M or 3000*n*(delta-n) > M*T:
                continue
            if 10*n*(min(G*n % M, -G*n % M)-n) > (T+6000)*M:
                continue
            hits.add((n, k))
    assert checked == 1448 and len(hits) == 17
    print("PASS 32 bands,", checked, "coefficient pairs,", len(hits), "surviving (n,k) pairs")
    return sorted(hits)


B = 10**14
P, H, G0, L = 21158830156310, 6350478436770, 72490691406920, 79554446391871
C = (B+P)//2-H
D = C+2*H
J = B-2*H-L
BASE = (C-P)*(2*L-C-P)
RAW = (P-L)**2-(G0-L)**2+(H//2)**2
TARGET = 4*BASE+4*H*(L-P)+RAW


def cash(n, k, e):
    # Direct piecewise evaluations of the two prices, in units 1/(2 B² n²).
    def diag(v):
        x = (n-abs(v))*B
        if x < C*n:
            return 2*max(0, (x-n*P)*(n*(2*L-P)-x))
        at_d = n*n*(BASE+(L-P)*(D-C))
        if x > D*n:
            return 2*(at_d+(x-D*n)*(n*(2*B-D)-x))
        return 2*(n*n*BASE+n*(L-P)*(x-C*n))

    def axis(v):
        x = (n-abs(v))*B
        if x > G0*n:
            return 0
        if 2*abs(x-P*n) <= H*n:
            return n*n*RAW+2*(P-L)*n*(x-P*n)
        return (x-n*L)**2-n*n*(G0-L)**2

    ax = sum(axis(i) for i in range(1-n, n, 2))
    # Only use levels realised by sites. The possible extra diagonal term at n has price zero.
    ds = sum(diag(i) for i in range(1-n+e, n, 2))
    dd = sum(diag(i) for i in range(1-n+(n-1-e)%2, n, 2))
    return n*n*k*TARGET - 2*(2*ax+ds+dd)


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so all checks remain active")
    algebra()
    assert (B+P) % 2 == H % 2 == 0
    assert J**2 >= (G0-L)**2+(H//2)**2 and TARGET == 15928260117596586540237426525
    ok, exceptions, small = [], [], []
    for n, k in candidates():
        if n == 1:
            assert k > 1
            small.append(k)
            continue
        for e in (0, 1):
            delta = cash(n, k, e)
            if delta > 0:
                ok.append((Q(delta, TARGET*n*n), n, e, k))
            else:
                exceptions.append((n, e, k))
    assert small == [2, 3] and len(ok) == 29 and exceptions == [(5, 1, 8)]
    slack, n, e, k = min(ok)
    print("PASS single site, 29 strict bills, sole exception (n,e,k) =", exceptions[0])
    print("Smallest certified price margin", (n, e, k), slack)
    print("PASS signed gap 1/(3000 sqrt(n)), subject to the analytic inequalities")


if __name__ == "__main__":
    verify()
