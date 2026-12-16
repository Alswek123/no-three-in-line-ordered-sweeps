"""Construct inverse sets, and count the lines geometrically over prime fields."""
from itertools import combinations, count
from math import isqrt

INF = (0, 1, 0)
ZERO = (0, 0, 1)


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))


def field(d, modulus, residue):
    bound = 136*(d+2)**2 - 30*(d+2) + 1
    return next(p for p in count(bound + (residue-bound) % modulus, modulus) if prime(p))


def generator(p):
    ds = {i for i in range(2, isqrt(p-1)+1) if (p-1) % i == 0}
    ds.update((p-1)//i for i in ds.copy())
    return next(g for g in range(2, p) if all(pow(g, i, p) != 1 for i in ds))


def chi(x, p):
    r = pow(x % p, (p-1)//2, p)
    return 0 if not r else (1 if r == 1 else -1)


def joining(P, Q, p):
    a, b, c = P
    d, e, f = Q
    l = ((b*f-c*e) % p, (c*d-a*f) % p, (a*e-b*d) % p)
    w = pow(next(t for t in l if t), -1, p)
    return tuple(w*t % p for t in l)


def geometric_count(p, R):
    """Count every line through at least two changes, including the main line."""
    incidence = {}
    for P, Q in combinations(sorted(R), 2):
        incidence.setdefault(joining(P, Q, p), set()).update((P, Q))
    tangents = sum(1 + chi(x*x-y*z, p) for x, y, z in R)
    total = len(R)*(p+1)
    for (a, b, c), pts in incidence.items():
        correction = len(pts)//2 * 2
        total -= correction
        if (a*a-4*b*c) % p == 0:
            tangents -= correction
    return p+1+total-2*tangents


def full_count(p, R):
    """Toggle every line of the pencils through the actual points of S."""
    C = {(t, t*t % p, 1) for t in range(p)} | {INF}
    S = C ^ R
    lines = set()
    for x, y, z in S:
        if z:
            lines.symmetric_difference_update((m, (y-m*x) % p) for m in range(p))
            lines.symmetric_difference_update({(p, x)})
        else:
            assert (x, y, z) == INF
            lines.symmetric_difference_update((p, x0) for x0 in range(p+1))
    return len(lines), len(S)


def L(d, k):
    return k*d-(3*k*k+1)//2


def sample(p, d, k, T, sigma, small=False):
    assert prime(p) and p % 2 and d % 2 == 0 and (2*k+3)**2 < d
    assert small or p >= 136*(d+2)**2 - 30*(d+2) + 1
    assert len(T) == k and len(set(T)) == k
    g = generator(p)
    residues = {(a+b) % (p-1) for a in T for b in T}
    assert sum(i % 2 == 0 for i in residues) == sigma
    threshold = L(d, k) + 2-k + 2*sigma
    totals = [0, 0, 0]
    checks = []
    for j in range(L(d, k), L(d, k+1)):
        a = k+1 if (j-k) % 2 else (k+2 if j >= threshold else k)
        totals[a-k] += 1
        if a == k+2:
            v, c, e = k, 2, (j-threshold)//2
        else:
            v = max(k-1, 0)
            c = a-v
            e = (j-v*d+(v*v+1)//2-c)//2
        assert 0 <= c <= 2 and e >= 0
        off = [pow(g, i, p) for i in T[:v]]
        R = {(x, x*x % p, 1) for x in off} | set([ZERO, INF][:c])
        projections = {(0, -x*y % p, 1) for x in off for y in off}
        if a == k+2:
            R.update(projections)
        assert len(R)+e <= d
        for sign, add in [(1, e), (-1, d-len(R)-e)]:
            for y in range(1, p):
                if not add:
                    break
                P = (0, y, 1)
                if P not in projections and chi(-y, p) == sign:
                    R.add(P)
                    add -= 1
            assert add == 0
        assert len(R) == d
        n = p+1 + sum(1 if (x*x-y*z) % p else -1 for x, y, z in R)
        w = geometric_count(p, R)
        assert n == p+1+d-2*a and w == (d+1)*p+1-2*j
        if small:
            assert (w, n) == full_count(p, R)
        if j in (threshold-2, threshold) or (d == 50 and j == 96):
            checks.append((j, w, n))
    print('p', p, 'd', d, 'k', k, 'sigma', sigma, 'cases', totals,
          'threshold', threshold, 'samples (j, w, n)', checks)
    return sum(totals)


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    small = sample(47, 10, 0, [], 0, True)
    small += sample(101, 26, 1, [0], 1, True)
    small += sample(229, 50, 2, [0, 1], 2, True)
    print('All lines counted for', small, 'auxiliary examples below the theorem bound')
    large = 0
    for p in (field(50, 4, 3), field(50, 4, 1)):
        large += sample(p, 50, 0, [], 0)
        large += sample(p, 50, 1, [0], 1)
        pair = [0, (p-1)//2] if p % 4 == 3 else [0, 1]
        large += sample(p, 50, 2, pair, 1 if p % 4 == 3 else 2)
    p = field(442, 80, 41)
    T = [x*((p-1)//40) for x in (0, 1, 8, 11, 16, 21, 24, 31, 32)]
    large += sample(p, 442, 9, T, 8)
    print('Geometric counts passed for', large, 'examples in the theorem range')


if __name__ == '__main__':
    main()
