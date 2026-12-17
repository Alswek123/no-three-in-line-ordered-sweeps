"""Independent finite checks for prime-power torus witnesses. Standard library only."""
from itertools import product
from math import isqrt
from collections import Counter


def require(ok, *what):
    if not ok:
        raise ValueError(what)


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def digits(p, a, y):
    """Closed finite sum. Compare the recursive Lean function code."""
    step = 2 if p == 2 else 3
    value = 0
    for j in range(a):
        y, t = divmod(y, p)
        value += p ** (1 + j * step) * (t*t + p*t)
    require(y == 0, 'digit length')
    return value


def witness(p, a):
    require(prime(p) and a >= 1, 'domain')
    b = (2 if p == 2 else 3) * a - 1
    m, n = p**b, p**a
    S = [((e + digits(p, a, y)) % m, y) for y in range(n) for e in range(2)]
    require(len(set(S)) == 2*n, p, a, 'repetition')
    return b, S


def directions(p, a, b):
    """Generate labels X*x+Y*y modulo M, with a matching subgroup step."""
    n = p**a
    k = b-a
    for t in range(n):
        yield -t, 1, n, (1, t)
    for l in range(1, k):
        for u in range(n):
            if u % p:
                yield 1, -p**l*u, n*p**l, (p**l*u, 1)
    for t in range(n):
        if k or t % p == 0:
            yield 1, -p**k*t, n*p**k, (p**k*t, 1)


def check(p, a):
    b, S = witness(p, a)
    n = p**a
    m = p**b
    k = b-a
    number = 0
    for X,Y,M,(u,v) in directions(p,a,b):
        counts = Counter((X*x + Y*y) % M for x,y in S)
        require(max(counts.values()) <= 2, p, a, b, X, Y, M)
        if Y == 1:
            require(len(counts) == n and min(counts.values()) == 2, p,a,'full family')
        if m*n <= 3000:
            # Test the invariant against the actual subgroup on small cases.
            line = {(u*i % m, v*i % n) for i in range(m)}
            require(line == {(x,y) for x,y in product(range(m),range(n))
                             if (X*x+Y*y) % M == 0}, p, a, u, v)
        number += 1
    require(number == n+k*(n-n//p)+n//p, p, a, number)
    # A small-board test of all cyclic subgroups, including nonprimitive steps.
    if m*n <= 1000:
        for u,v in product(range(m),range(n)):
            line = {(u*i % m, v*i % n) for i in range(m)}
            for x,y in S:
                hits = sum(((s-x) % m, (t-y) % n) in line for s,t in S)
                require(hits <= 2, p, a, u, v, x, y)
    print(f'PASS p={p:2} a={a} b={b:2} torus={m}x{n} sites={len(S)} directions={number}')
    return len(S)*number


def main():
    total = tests = 0
    for p,a_max in [(2,9),(3,5),(5,4),(7,3),(11,2),(13,2),(17,2),(19,2),(23,2)]:
        for a in range(1,a_max+1):
            total += check(p,a)
            tests += 1
    print('PASS', tests, 'constructions and', total, 'site-direction evaluations')
    print('These finite tests check witnesses only. The Lean proof covers all parameters.')


if __name__ == "__main__":
    main()
