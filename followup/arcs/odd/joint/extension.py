"""Direct checks in quartic fields of the outside point configuration."""
from itertools import combinations
from families import generator, powers

# Use the power basis in F_p[z]/(z^4-g), p=1 mod 4, g primitive.
# With these parameters z^4-g is irreducible, also tested below.
one = (1, 0, 0, 0)
zero = (0, 0, 0, 0)


def mul(x, y):
    u = [0]*4
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            k = i+j
            u[k % 4] += a*b*(g if k >= 4 else 1)
    return tuple(c % p for c in u)


def power(x, n):
    a = one
    while n:
        if n % 2:
            a = mul(a, x)
        x = mul(x, x)
        n //= 2
    return a


def sub(x, y):
    return tuple((a-b) % p for a, b in zip(x, y))


def cross(P, Q):
    return tuple(sub(mul(P[i], Q[j]), mul(P[j], Q[i])) for i, j in [(1, 2), (2, 0), (0, 1)])


def incident(L, P):
    terms = [mul(x, y) for x, y in zip(L, P)]
    return all(sum(u) % p == 0 for u in zip(*terms))


def rank(V):
    rows = [list(x) for x in V]
    j = 0
    for col in range(4):
        i = next((i for i in range(j, len(rows)) if rows[i][col]), None)
        if i is None:
            continue
        rows[i], rows[j] = rows[j], rows[i]
        for i in range(j+1, len(rows)):
            a, b = rows[j][col], rows[i][col]
            rows[i] = [(a*x-b*y) % p for x, y in zip(rows[i], rows[j])]
        j += 1
    return j


def check():
    z = (0, 1, 0, 0)
    assert p % 4 == 1
    assert power(z, p**4) == z and power(z, p**2) != z
    # No common root with X^(p^2)-X, since the remainder is a nonzero multiple of z.
    assert all(c == 0 for i, c in enumerate(power(z, p**2)) if i != 1)
    rays = list(powers(p, g, 0, p//9))
    forbidden = {r*r % p for r in rays} | {pow(r, -1, p) for r in rays}
    other = [s for s in range(1, p) if s not in forbidden][:2*p//5-len(rays)]
    points = [((r*r % p, 0, 0, 0), (1, r, 0, 0), one) for r in rays]
    points += [((s, 1, 0, 0), (1, s*s % p, s, 0), one) for s in other]
    assert all(rank(P) == (2 if i < len(rays) else 3) for i, P in enumerate(points))
    by_pair = {}
    for (i, P), (j, Q) in combinations(enumerate(points), 2):
        L = cross(P, Q)
        by_pair[i, j] = L
        if j < len(rays):
            target = ((-rays[i]*rays[j] % p, 0, 0, 0), one, one)
            assert incident(L, target) and rank(L) == 2
        else:
            assert rank(L) == 3
    triples = 0
    for i, j, k in combinations(range(len(points)), 3):
        assert not incident(by_pair[i, j], points[k])
        triples += 1
    print(p, 'outside points', len(points), 'line ranks', len(by_pair), 'triples', triples)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    for p in (13, 17, 29, 37, 41, 53, 73, 97, 149):
        g = generator(p)
        check()
    print('PASS subplane incidences and absence of collinear triples in nine quartic fields')
