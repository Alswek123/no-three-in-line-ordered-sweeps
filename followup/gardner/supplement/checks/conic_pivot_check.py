"""Elementary checks for Section 9. These concern finite examples."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random


def factors(n):
    p = 2
    while p*p <= n:
        a = 0
        while n % p == 0:
            a += 1
            n //= p
        if a:
            yield p, a
        p += 1
    if n > 1:
        yield n, 1


def F(q):
    a = Fraction(1)
    for p, j in factors(q):
        a *= 1 + j * Fraction(p-1, p)
    return a


def local(A, B, p, s):
    if A % p == 0:
        return Fraction(1, p**s)
    b = 0
    while b < s and B % p == 0:
        b += 1
        B //= p
    if 2*b >= s:
        return F(p**(s//2))
    return F(p**b) + Fraction(1, p**(s-2*b))


def density(A, B, D, count):
    assert gcd(A, B, D) == 1
    target = Fraction(1)
    for p, s in factors(D):
        a = local(A, B, p, s)
        assert a <= F(p**(s//2)) + Fraction(s % 2, p)
        target *= a
    direct = sum(gcd(A*t+B,D) for t in range(D) if t*(A*t+B) % D == 0)
    assert direct == D*target, (A,B,D,direct,target)
    count["densities"] += 1


def run():
    counts = Counter()
    for A, B, D in product(range(-4,5),range(-4,5),range(1,257)):
        if gcd(A, B, D) == 1:
            density(A, B, D, counts)
    rng = Random(271)
    for p in [2,3,5,7,11,13]:
        s = 1
        while p**s <= 100000:
            for b in range(s+1):
                density(rng.randrange(1,p),p**b,p**s,counts)
            s += 1
    for q in [6, 12, 30, 60, 90]:
        assert sum(gcd(q,k) for k in range(q)) == q * F(q)
        T = 3*q+5
        low = F(q)*sum(Fraction(1,j) for j in range(1,T//q+1))-1
        for t in range(-T,T+1):
            total = sum(Fraction(gcd(q, t+u), max(q, abs(t+u)))
                        for u in range(-T,T+1) if u != t)
            assert total >= low
            counts["signed_pivots"] += 1
    print("PASS", dict(counts))


if __name__ == "__main__":
    run()
