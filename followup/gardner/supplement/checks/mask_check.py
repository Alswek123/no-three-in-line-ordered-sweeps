"""Finite arithmetic checks for Sections 2 and 4–7. No dependencies."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm
from random import Random


def divisor_check(count):
    # q is a square here, so the square-root identity can be checked exactly
    # by adjoining formal square roots on the two sides.
    for factors in ({5: 2, 7: 2, 11: 2}, {5: 4, 7: 2}, {7: 6}):
        divisors = [1]
        for prime, power in factors.items():
            divisors = [x * prime**j for x in divisors for j in range(power + 1)]
        q = max(divisors)

        def add_root(values, num, den, mult=1):
            g = gcd(num, den)
            num //= g
            den //= g
            w = num * den
            a = 1
            for p in factors:
                while w % (p*p) == 0:
                    a *= p
                    w //= p*p
            values[w] += Fraction(a, den * mult)

        lhs = Counter()
        for d, e in product(divisors, repeat=2):
            add_root(lhs, d * e, q, gcd(d, e))
            assert lcm(q // d, q // e) == q // gcd(d, e)
            count["weighted_divisor_pairs"] += 1
        rhs = Counter({1: Fraction(1)})
        for p, a in factors.items():
            prev = rhs
            rhs = Counter()
            for rad, mult in prev.items():
                for i, j in product(range(a+1), repeat=2):
                    add_root(rhs, rad, p**(a-abs(i-j)), 1 / mult)
        assert lhs == rhs


def prefix_check(count):
    # All ternary isometries on two digits, and all histories with at most
    # two compatible earlier prescriptions. Most- and least-likely extensions
    # are both included in the count.
    graph = Counter()
    digits = tuple(permutations(range(3)))
    for root, a, b, c in product(digits, repeat=4):
        high = a, b, c
        points = [(x, root[x % 3] + 3*high[x % 3][x // 3]) for x in range(9)]
        for size in range(4):
            graph.update(combinations(points, size))
    assert graph[()] == 6**4
    for sample, ways in graph.items():
        if not sample:
            continue
        for new in sample:
            history = tuple(a for a in sample if a != new)
            weight = 1
            for old in history:
                for d in (1, 3, 9):
                    if all((x-y) % d == 0 for x, y in zip(old, new)):
                        weight += d
            assert 9 * ways <= 3 * weight * graph[history]
            count["conditional_prefixes"] += 1


def local_check(count):
    for prime in (5, 7):
        for exp in (1, 2):
            for i in range(1, 2 * exp + 2):
                mod = prime**i
                # Count using the linear congruence in the second coordinate.
                p, q, t = 19, prime**exp, 12
                g = gcd(q*q, mod)
                n = sum(g for a in range(mod) if (p*a*a - 2*t*q*a) % g == 0)
                assert n * prime**((i+1)//2) <= mod * mod
                count["local_densities"] += 1


def mask_check(count):
    rng = Random(721953)
    p, q, r, M = 19, 175, 11, 729
    runs = [[] for _ in range(p)]
    for t in range(0, 3*q//4+1, 3):
        if gcd(t, q) == 1:
            runs[t % p].append(t)
    assert all(runs)

    # A centre set in each colour. The graphs below preserve all 3-adic
    # distances. The disjoint residue palettes make their union admissible.
    groups = {i: rng.randrange(3) for i in range(r)}
    shifts = [rng.randrange(M) for _ in range(3)]
    centres = []
    for x in range(0, M, r):
        for i, shift in enumerate(shifts):
            y = (x + shift) % M
            if groups[y % r] == i:
                centres.append((x, y))
    for c, b in combinations(centres, 2):
        dx, dy = c[0]-b[0], c[1]-b[1]
        for t in range(0, 3*q//4+1, 3):
            assert q*q*dy - 2*t*q*dx + p*dx*dx
            count["nonresonances"] += 1
        for s in range(0, 3*q//2+1, 3):
            assert q * dy != s * dx
            count["same_centre_exclusions"] += 1

    # Prescribe targets on and off the residue parabola. Keep only the
    # centre box, with no angular or board restriction in these identities.
    for trial in range(240):
        params = [rng.choice(run) for run in runs]
        t, u = rng.sample(params, 2)
        cx, cy = rng.choice(centres)
        d = gcd(q, t+u)
        f = q//d
        j = rng.choice((2 if d*(u-t) % p == 1 else 1, p))
        X = q*t + p*cx + j*f
        Y = t*t + p*cy + j*((t+u)//d)
        on = (X*X - q*q*Y) % p == 0
        assert on == (j == p)
        lines = []
        for a, b in combinations(params, 2):
            s = a+b
            num = q*Y - s*X + q*a*b
            if num % p:
                continue
            d = gcd(q, s)
            f = q//d
            pairs = []
            colour_residue = num*pow(p*q, -1, r) % r
            for x in range(0, M, r):
                y, rem = divmod(num//p + s*x, q)
                if rem or not (0 <= y < M):
                    continue
                assert y % r == colour_residue
                x0, y0 = X-p*x, Y-p*y
                assert (q*a - x0) % f == 0
                k = (x0 - q*a)//f
                assert y0 == a*a+k*(s//d)
                assert x0*x0 - q*q*y0 == f*f*k*(k-d*(b-a))
                if pairs:
                    assert x - pairs[-1][0] == r*f
                    assert y - pairs[-1][1] == r*(s//d)
                pairs.append((x, y))
                count["colour_and_chord_identities"] += 1
            if pairs:
                lines.append((s, f, pairs))
        assert lines
        for (s, f, c), (t, g, b) in combinations(lines, 2):
            assert s != t
            for (x, y), (v, w) in product(c, b):
                if x == v:
                    if y == w:
                        assert not on
                        count["coincident_centres"] += 1
                    continue
                delta = abs(x-v)
                assert delta % (r*gcd(f, g)) == 0
                D = 1
                while delta % D == 0:
                    assert D*r*gcd(f, g) < M
                    count["prefix_cutoffs"] += 1
                    D *= 3


if __name__ == "__main__":
    count = Counter()
    for check in divisor_check, prefix_check, local_check, mask_check:
        check(count)
    print("PASS")
    for key in sorted(count):
        print(key, count[key])
