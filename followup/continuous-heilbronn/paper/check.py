"""Exact auxiliary checks for 'A two-coordinate lower bound for the
Heilbronn triangle problem'. Run with Python 3.10+, assertions enabled.

This is an illustration of the general proof. The finite examples are
not used to infer the asymptotic estimates or the existence of good sets.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, isqrt, prod
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def sign(p):
    return (-1) ** sum(i > j for i, j in combinations(p, 2))


perms = list(permutations(range(3)))
weights = (1, 1, Q(-1, 30), -3)
# Laurent polynomials, in the row order of equation (3).
rows = (
    ({0: 1}, {-3: -1, -2: -1}, {3: 1, 2: 6}),
    ({0: 1}, {1: -15}, {-1: 1}),
    ({-3: -1}, {2: 6}, {1: 15, 0: 30}),
    ({3: 1}, {-2: 1}, {-1: 1, 0: Q(1, 3)}),
)


def verify_wedges():
    # Keep each ordered exponent triple, including zero coefficients.
    lhs, rhs = defaultdict(Q), defaultdict(Q)
    for ps in product(perms, repeat=3):
        exps = tuple(sum(s) - 3 for s in zip(*ps))
        lhs[exps] += prod(sign(p) for p in ps)
    for w, triple in zip(weights, rows):
        for p in perms:
            for monomials in product(*(triple[i].items() for i in p)):
                exps, coeffs = zip(*monomials)
                rhs[exps] += sign(p) * w * prod(coeffs)
    left = {k: v for k, v in lhs.items() if v}
    right = {k: v for k, v in rhs.items() if v}
    assert len(left) == 30 and left == right
    unique = {tuple(i + 3 for i in ex): v for ex, v in left.items()
              if ex[0] < ex[1] < ex[2]}
    assert unique == {(0, 3, 6): 1, (0, 4, 5): -3, (1, 2, 6): -3,
                      (1, 3, 5): 6, (2, 3, 4): -15}
    print("Wedges: 216 signed products, 30 nonzero ordered coefficients, OK")


def det(u, v, w):
    return (u[0]*(v[1]*w[2]-v[2]*w[1]) +
            u[1]*(v[2]*w[0]-v[0]*w[2]) +
            u[2]*(v[0]*w[1]-v[1]*w[0]))


def prime_at_least(n):
    n = n | 1
    while any(n % f == 0 for f in range(3, isqrt(n)+1, 2)):
        n += 2
    return n


def red(x, r):
    return (x.numerator * pow(x.denominator, -1, r)) % r


def columns(z, r):
    return [tuple(sum(red(a, r)*pow(z, i, r) for i, a in f.items()) % r
                  for f in t) for t in rows]


def select_coordinates(r):
    coords, used = [], [set() for _ in range(5)]
    for z in range(1, r):
        test = [pow(z, 6, r)]
        for a, b, _ in columns(z, r):
            test.append((pow(a, -1, r)*b) % r)
        if not any(x in s for x, s in zip(test, used)):
            coords.append(z)
            for x, s in zip(test, used):
                s.add(x)
    return coords


def sl_map(r, dim, rng):
    # Fixed determinant-one examples. Uniform generation is unnecessary here.
    steps = [(*rng.sample(range(dim), 2), rng.randrange(r)) for _ in range(13)]
    shift = [rng.randrange(r) for _ in range(2)] if dim == 2 else None

    def apply(v):
        z = list(v[-dim:])
        for i, j, a in steps:
            z[i] = (z[i] + a*z[j]) % r
        if dim == 2:
            return tuple((i + j) % r for i, j in zip(z, shift))
        return tuple(z)
    return apply


def normalized(z, r):
    return (prod(j-i for i, j in combinations(z, 2)) * pow(prod(z), -1, r)) % r


def independent(u, v, p):
    return any((u[i]*v[j] - u[j]*v[i]) % p
               for i, j in combinations(range(3), 2))


def equal_side(r):
    """Certify a ceiling in (2) without a floating-point logarithm.

    For x=(r-1)/(r+1), log r = 2*sum_{k>=0} x^(2k+1)/(2k+1).
    Bound the rest of this positive series by a geometric tail.
    """
    x = Q(r-1, r+1)
    k = 128
    lower = sum(2*x**(2*i+1)/(2*i+1) for i in range(k))
    upper = lower + 2*x**(2*k+1)/((2*k+1)*(1-x*x))
    m = next(t for t in range(1, r+1) if t**17 >= r**16*upper)
    assert (m-1)**17 < r**16*lower and m < r
    return m


def extra_digit_test(coords, primes, local, m, r):
    # On a changed y, at A_y the projections of the other two columns
    # after choosing a repeated one are distinct mod r. Vary one lower
    # digit through its whole range and check injectivity mod r^2.
    i = 3
    coeff = prod(primes)//primes[i]
    tests = 0
    for z, zz in permutations(coords, 2):
        a, b, c = local[i, z, 0], local[i, z, 1], local[i, zz, 0]
        row = 2 if (b[1]-c[1]) % r else 1
        vals = set()
        for digit in range(m):
            aa = list(a)
            aa[row] = aa[row] % r + r*digit
            t = coeff*det(aa, b, c)
            assert t % r == 0
            vals.add((t//r) % r)
        assert len(vals) == m
        tests += 1
    print("Square divisibility: injective digit changes for", tests, "ordered pairs")


def finite_example(r=43):
    rng = Random(20261218)
    assert r == prime_at_least(r) and r % 3 == 1
    lam = next(z for z in range(2, r) if pow(z, (r-1)//3, r) != 1)
    coords = select_coordinates(r)
    assert len(coords) >= 5
    # A, B, C for x, then A, B, C, D for y.
    positions = [(0, j) for j in (0, 1, 2)] + [(1, j) for j in range(4)]
    dims = [2, 2, 3, 2, 2, 3, 3]
    m = equal_side(r)
    # Disjoint intervals with multipliers increasing separately in each
    # dimension. This sample takes the least prime in each interval.
    constants = [240, 720, 240, 2160, 6480, 720, 2160]
    lows = [c*(r*m)**d for c, d in zip(constants, dims)]
    assert all(2*min(a, b) < max(a, b) for a, b in combinations(lows, 2))
    primes = [prime_at_least(a) for a in lows]
    assert all(a <= p <= 2*a for a, p in zip(lows, primes))
    assert len(set(primes)) == 7 and min(primes) > r
    L, h = prod(primes), r*prod(primes)
    transforms = [sl_map(r, d, rng) for d in dims]
    lut = {z: columns(z, r) for z in coords}
    local = {}
    for i, (l, dim, (axis, j)) in enumerate(zip(primes, dims, positions)):
        multiplier = red(weights[j], r) * (lam if axis else 1) * pow(L//l, -1, r)
        for z in coords:
            a, b, c = lut[z][j]
            u = transforms[i]((a, b, c*multiplier % r))
            examples = []
            while len(examples) < 2:
                dig = tuple(rng.randrange(m) for _ in range(dim))
                P = ((1,) if dim == 2 else ()) + tuple(x+r*y for x, y in zip(u, dig))
                if gcd(*P) == 1 and P not in examples:
                    examples.append(P)
                    local[i, z, len(examples)-1] = P
        for (z, s), (zz, ss) in combinations(product(coords, range(2)), 2):
            assert independent(local[i, z, s], local[i, zz, ss], l)

    extra_digit_test(coords, primes, local, m, r)
    mods = [r] + primes
    crt = [h//l * pow(h//l, -1, l) for l in mods]
    sources = []
    for x, y, variant in product(coords, coords, (0, 1)):
        label = (x, y)
        polys = [local[i, label[axis], variant]
                 for i, (axis, j) in enumerate(positions)]
        a, b, c = lut[x][3]
        residues = [(a, b, (3*c) % r)]
        for (a, b, c), l in zip(polys, primes):
            residues.append((a, b, c*(L//l) % l))
        full = tuple(sum(e*z for e, z in zip(crt, row)) % h for row in zip(*residues))
        assert all(tuple(j % l for j in full) == v for v, l in zip(residues, mods))
        sources.append((label, full, polys))
    assert len({s[1] for s in sources}) == len(sources)
    counts = Counter()
    for triple in combinations_with_replacement(sources, 3):
        labels, cols, blocks = zip(*triple)
        xs, ys = zip(*labels)
        det_full = det(*cols)
        pieces = [det(*vs) for vs in zip(*blocks)]
        assert all(30*abs(J) < l for J, l in zip(pieces, primes))
        t = sum((L//l)*J for l, J in zip(primes, pieces))
        assert 4*abs(t) < L and (t-det_full) % L == 0
        signal = (normalized(xs, r)**3 + lam*normalized(ys, r)**3) % r
        assert (t-det_full) % r == signal
        E = len(set(xs)) < 3 and len(set(ys)) < 3
        assert (signal == 0) == E
        small = (det_full+h//2) % h - h//2
        assert (abs(small) <= L//2) == E
        if E:
            assert small == t
            counts["corner" if len(set(labels)) == 3 else "repeat"] += 1
        else:
            counts["other"] += 1
    assert all(counts[k] for k in ("corner", "repeat", "other"))
    print(f"Field: r={r}, noncube={lam}, m={m}, coordinates={len(coords)}, "
          f"sources={len(sources)}")
    print("CRT primes:", *primes)
    print("Triples (unordered with replacement):", sum(counts.values()),
          "repeat", counts["repeat"], "corner", counts["corner"],
          "other", counts["other"])


def scales():
    # A pair (u,v) means r^u times (log r)^v. Multiplicative expressions
    # become linear combinations of pairs. Check both exponents exactly.
    def lin(*terms):
        return tuple(sum(c*x[i] for c, x in terms) for i in range(2))

    r = (1, 0)
    m = (Q(16, 17), Q(1, 17))
    F = lin((17, m))
    H = lin((18, r), (1, F))
    K = lin((2, m))
    q = lin((34, r))
    N3 = lin((156, r), (3, F), (4, m))
    P = lin((70, r), (1, F), (2, m))
    mu = lin((2, r), (1, F), (-3, H), (-1, q), (-1, K))
    assert F == (16, 1) and H == (34, 1)
    assert (sum([2, 2, 3, 2, 2, 3, 3]) == 17)
    assert lin((1, N3), (-3, H), (-3, q), (-4, m)) == (0, 0)  # shell
    assert lin((1, H), (-2, r), (-2, F)) == (0, -1)   # large normals
    assert lin((2, H), (-1, q), (-2, r), (-2, F)) == (0, 0)  # (33)
    assert lin((1, mu), (1, N3)) == P
    assert lin((3, mu), (2, N3), (1, H), (-2, r)) == P
    assert lin((2, P), (1, H), (-1, r), (-1, N3)) == r
    assert P == (Q(1494, 17), Q(19, 17))
    assert 1/P[0] == Q(17, 1494) > Q(1, 88)
    assert P[1]/P[0] == Q(19, 1494)
    # Size of N/h compared to the determinant scale L.
    assert N3[0]/3 - H[0] > H[0]-1
    a = m[0]
    for x, y in product((False, True), repeat=2):  # True means changed
        label = -4 + int(x) + int(y)
        xloss = 0 if x else 1 + 7*(1-a)
        yloss = 0 if y else 10*(1-a)
        extra = -a if not x and y else 0
        assert label + xloss + yloss + extra <= -2
        if x or y:
            local = -(7*(1+a) if x else 14*a) - (10*(1+a) if y else 20*a)
            assert local + label <= -35
    for t in range(4):  # active places
        B = 3*t*(1+a)
        assert 2*B-34 <= a
        assert a - 8*a + 2*t <= -Q(10, 17)
    assert 7*(1-a) - 2*a == -Q(25, 17)
    assert a-1 < 0 and 2*a-2 < 0
    print("Population: r^(1494/17) times (log r)^(19/17)")
    print("Saving exponent 17/1494, logarithmic loss exponent 19/1494")
    print("All exact checks passed.")


if __name__ == "__main__":
    verify_wedges()
    finite_example()
    scales()
