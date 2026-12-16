"""An exact joint law for a rational parameter in the sharp two-interval range.

Examples
    python -B -S construct.py 1/10 --exact
    python -B -S construct.py 0.48
    python -B -S construct.py 9/10
"""

import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import total_ordering
from math import isqrt
from pathlib import Path

from complete import add, require, sub


@total_ordering
class Quad:
    """p + q sqrt(r) for one fixed nonsquare r, or just p if r is square."""

    rad = F(0)

    def __init__(self, p, q=0):
        self.p = F(p)
        self.q = F(q)

    def __neg__(self):
        return Quad(-self.p, -self.q)

    def __add__(self, other):
        return Quad(self.p + other.p, self.q + other.q)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Quad(
            self.p * other.p + self.rad * self.q * other.q,
            self.p * other.q + self.q * other.p,
        )

    def __truediv__(self, other):
        y = self * Quad(other.p, -other.q)
        d = other.p**2 - self.rad * other.q**2
        return Quad(y.p / d, y.q / d)

    def __eq__(self, other):
        return self.p == other.p and self.q == other.q

    def __lt__(self, other):
        d = self - other
        if d.q == 0:
            return d.p < 0
        if d.q < 0:
            return d.p <= 0 or d.p**2 < self.rad * d.q**2
        return d.p < 0 and d.p**2 > self.rad * d.q**2

    def decimal(self):
        def dec(f):
            return Decimal(f.numerator) / Decimal(f.denominator)

        with localcontext() as ctx:
            ctx.prec = 50
            return format(dec(self.p) + dec(self.q) * dec(self.rad).sqrt(), ".12f")

    def __str__(self):
        return f"({self.p}) + ({self.q})*sqrt({self.rad})"


zero, one = Quad(0), Quad(1)


def root(r):
    a, b = isqrt(r.numerator), isqrt(r.denominator)
    if F(a * a, b * b) == r:
        Quad.rad = F(0)
        return Quad(F(a, b))
    Quad.rad = r
    return Quad(0, 1)


def weights(labels, values, edges, n):
    # Work with all rows. Treat different formal labels separately even
    # if their concrete values happen to agree for this parameter.
    tags = [(0,) * 5] + [tuple(n * int(k == i) for k in range(5)) for i in range(5)]
    z, u, a, b, c, d = tags
    target = {
        (j, x): Quad((-1) ** k)
        for j, group in enumerate([(z, u), (z, u), (a, b, c, d)])
        for k, x in enumerate(group)
    }
    keys = {(min(k, 2), x) for pt in labels for k, x in enumerate(pt)} | set(target)
    m = len(edges)
    rows = {k: [zero] * m + [target.get(k, zero)] for k in sorted(keys)}
    for s, (i, j) in enumerate(edges):
        for k in range(4):
            density = one / (values[j][k] - values[i][k])
            rows[min(k, 2), labels[i][k]][s] += density
            rows[min(k, 2), labels[j][k]][s] -= density
    A = list(rows.values())
    # Forward elimination, then back-substitution.
    for i in range(m):
        j = next(k for k in range(i, len(A)) if A[k][i] != zero)
        A[i], A[j] = A[j], A[i]
        for h in range(i + 1, len(A)):
            if A[h][i] == zero:
                continue
            r = A[h][i] / A[i][i]
            for k in range(i, m + 1):
                if A[i][k] != zero:
                    A[h][k] -= r * A[i][k]
    x = [zero] * m
    for i in reversed(range(m)):
        x[i] = (A[i][-1] - sum((A[i][k] * x[k] for k in range(i + 1, m)), zero)) / A[i][i]
    require(min(x) > zero and sum(x, zero) == one, "mass or sign")
    require(all(r[-1] == zero for r in A[m:]), "inconsistent extra row")
    return x


def intervals(v, edges, x, endpoints):
    a, b, c, d = endpoints
    total = 0
    for forms, goals in zip(
        [(0,), (1,), (2, 3)], [[(zero, one)], [(zero, one)], [(a, b), (c, d)]]
    ):
        spans = []
        cuts = [z for i in goals for z in i]
        for (i, j), m in zip(edges, x):
            for k in forms:
                l, h = sorted((v[i][k], v[j][k]))
                spans.append((l, h, m / (h - l)))
                cuts.extend((l, h))
        cuts.sort()
        for lo, hi in zip(cuts, cuts[1:]):
            if lo == hi:
                continue
            w = sum((r for l, h, r in spans if l <= lo and hi <= h), zero)
            target = Quad(sum(l <= lo and hi <= h for l, h in goals))
            require(w == target, "density on a knot interval")
            total += 1
    return total


def full_support(record):
    """Add the two corner links and bridge, if requested by the record."""
    l, h, n, corner, points, edges, _ = record
    points = [(tuple(x), tuple(y)) for x, y in points]
    edges = edges[:]
    if corner:
        null = (0,) * 5
        unit = (n, 0, 0, 0, 0)
        a = (0, n, 0, 0, 0)
        c = (0, 0, 0, n, 0)
        t = (0, -n // 2, n // 2, 0, 0)
        u = sub(add(unit, a), t)
        v = sub(u, c)
        high = sub(unit, add(t, t))
        for p, q in [
            ((u, high), (add(u, t), unit)),
            ((add(u, t), high), (add(u, add(t, t)), unit)),
            ((null, null), (u, v)),
        ]:
            i = len(points)
            points.extend([p, q])
            edges.append([i, i + 1])
    return [(x, y, add(x, y), sub(x, y)) for x, y in points], edges


def solve(t, record=None):
    t = F(t)
    r = min(t, 1 - t)
    if not 0 < r or (r <= F(12, 100) and 36 * r**3 - 48 * r**2 + 16 * r - 1 < 0):
        raise ValueError("Infeasible. The shorter interval must have length at least 2*tau.")
    s = 1 - r
    delta = root(1 + 1 / (12 * r * s))
    u = Quad(F(1, 2)) - Quad(s) * delta
    v = Quad(F(1, 2)) + Quad(r) * delta
    ends = (u - Quad(r), u + Quad(r), v - Quad(s), v + Quad(s))
    data = Path(__file__).with_name("pairs.dat").read_text(encoding="ascii")
    for number, line in enumerate(data.splitlines(), 1):
        info = json.loads(line)
        l, h, n = info[:3]
        if l <= 100000 * r <= h and (record is None or number == record):
            break
    else:
        raise ValueError("no matching record")
    labels, edges = full_support(info)

    def at(x):
        return sum((Quad(F(i, n)) * a for i, a in zip(x, (one, *ends))), zero)

    vertices = [tuple(map(at, p)) for p in labels]
    masses = weights(labels, vertices, edges, n)
    if t > F(1, 2):
        ends = tuple(one - x for x in reversed(ends))
        vertices = [(one - x, y, one - d, one - s) for x, y, s, d in vertices]
    for x, y, s, d in vertices:
        require(
            zero <= x <= one and zero <= y <= one and x + y == s and x - y == d, "support"
        )
    cuts = intervals(vertices, edges, masses, ends)
    return number, ends, vertices, edges, masses, cuts


def report(t, exact):
    k, ends, points, edges, masses, cuts = solve(t)
    print("PASS t", t, "record", k, "segments", len(edges), "interval checks", cuts)
    fmt = str if exact else Quad.decimal
    print("A B C D", *[fmt(x) for x in ends])
    print("Vertices with zero-based indices, then X and Y")
    for j, (x, y, _, _) in enumerate(points):
        print(j, fmt(x), fmt(y))
    print("Start vertex, end vertex, probability")
    for (i, j), m in zip(edges, masses):
        print(i, j, fmt(m))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("t", type=F, nargs="?", default=F(1, 10))
    parser.add_argument("--exact", action="store_true", help="show exact field elements")
    args = parser.parse_args()
    try:
        report(args.t, args.exact)
    except ValueError as err:
        parser.error(str(err))
