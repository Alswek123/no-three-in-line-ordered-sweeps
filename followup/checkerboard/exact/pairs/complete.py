"""Certify the complete two-interval criterion from explicit segment records.

All operations that validate signs and inequalities use integers. See the
companion paper for the reduction, the corner patch and the jump equations.
"""

import json
from math import isqrt
from pathlib import Path

S = 10**27
UNIT = S // 100000


def require(ok, message):
    if not ok:
        raise ValueError(message)


def ceil(n, d):
    return -(-n // d)


class Ball:
    """(a + b z + e)/S, |z| <= 1 shared, |e| <= r separately."""

    __slots__ = ("a", "b", "r")

    def __init__(self, a, b=0, r=0):
        self.a, self.b, self.r = a, b, r

    def __neg__(self):
        return Ball(-self.a, -self.b, self.r)

    def __add__(self, y):
        return Ball(self.a + y.a, self.b + y.b, self.r + y.r)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        a, b, r = self.a, self.b, self.r
        c, d, h = y.a, y.b, y.r
        x, ex = divmod(a * c, S)
        v, ev = divmod(a * d + b * c, S)
        rem = abs(a) * h + abs(c) * r + (abs(b) + r) * (abs(d) + h)
        return Ball(x, v, ceil(ex + ev + rem, S))

    def recip(self):
        # Bound 1/x - l by (1 - x*l)/x, l affine.
        a, b, r = self.a, self.b, self.r
        h = abs(a) - abs(b) - r
        if h <= 0:
            raise ArithmeticError("possible zero divisor")
        c = S * S // a
        d = -c * b // a
        rem = abs(S * S - a * c) + abs(a * d + b * c) + abs(b * d) + r * (abs(c) + abs(d))
        return Ball(c, d, ceil(rem, h))

    def sqrt(self):
        # Bound sqrt(x) - l by (x - l*l)/(sqrt(x) + l).
        a, b, r = self.a, self.b, self.r
        if a <= abs(b) + r:
            raise ArithmeticError("possible nonpositive radicand")
        c = isqrt(S * a)
        d = S * b // (2 * c)
        h = isqrt(S * (a - abs(b) - r)) + c - abs(d)
        if h <= 0:
            raise ArithmeticError("square root estimate")
        rem = abs(S * a - c * c) + abs(S * b - 2 * c * d) + d * d + S * r
        return Ball(c, d, ceil(rem, h))


def endpoints(l, h):
    require((l + h) % 2 == 0, "parameter midpoint")
    t = Ball((l + h) // 2, (h - l) // 2)
    one, half = Ball(S), Ball(S // 2)
    s = one - t
    d = (one + (Ball(12 * S) * t * s).recip()).sqrt()
    u, v = half - s * d, half + t * d
    return (one, u - t, u + t, v - s, v + s)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def evaluate(x, e):
    return Ball(
        *(
            sum((abs(k) if j == 2 else k) * getattr(y, key) for k, y in zip(x, e))
            for j, key in enumerate(("a", "b", "r"))
        )
    )


def inverse(a):
    # Rounded preconditioner only. The inequalities below check it.
    n = len(a)
    rows = [r[:] + [S * int(i == j) for j in range(n)] for i, r in enumerate(a)]
    for j in range(n):
        p = max(range(j, n), key=lambda i: abs(rows[i][j]))
        rows[j], rows[p] = rows[p], rows[j]
        v = rows[j]
        v = rows[j] = [k * S // v[j] for k in v]
        for i, r in enumerate(rows):
            if i != j and r[j]:
                rows[i] = [x - r[j] * y // S for x, y in zip(r, v)]
    return [r[n:] for r in rows]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def times(k, form):
    return tuple(k * x for x in form)


def goals(n, patch):
    """Formal linear labels scaled by n. Third item in each span indexes its height."""
    z = (0,) * 5
    e, a, b, c, d = [tuple(n * int(i == j) for i in range(5)) for j in range(5)]
    if not patch:
        return [[(z, e, 0)], [(z, e, 0)], [(a, b, 0), (c, d, 0)]]
    t = tuple(i // 2 for i in sub(b, a))
    u = sub(add(e, a), t)
    v = sub(u, c)
    x = add(u, times(2, t))
    y = sub(e, times(2, t))
    p = add(e, u)
    return [
        [(x, e, 0)],
        [(z, y, 0), (z, v, 1)],
        [
            (c, d, 0),
            (sub(p, times(2, t)), add(p, t), 2),
            (sub(p, t), add(p, times(2, t)), 2),
            (c, z, 3),
            (z, add(u, v), 4),
        ],
    ]


def setup(rec):
    low, high, n, patch, vertices, links, aux = rec
    require(0 < low < high <= 50000 and n > 0 and n % 2 == 0, "parameter range")
    require(patch in (0, 1) and (not patch or high <= 12000), "corner range")
    pts = []
    for x, y in vertices:
        require(len(x) == len(y) == 5 and all(type(v) == int for v in x + y), "coordinates")
        pts.append((tuple(x), tuple(y), add(x, y), sub(x, y)))
    require({i for pair in links for i in pair} == set(range(len(pts))), "links")
    g = goals(n, patch)
    keys = sorted({(min(2, k), v) for point in pts for k, v in enumerate(point)})
    targets = {}
    for k, spans in enumerate(g):
        for l, h, j in spans:
            targets.setdefault((k, l), []).append((j, 1))
            targets.setdefault((k, h), []).append((j, -1))
    require(set(targets) <= set(keys), "target labels")
    omissions = [(0, g[0][0][0]), (1, g[1][0][0]), (1, g[1][0][1])]
    left = set()
    if not patch:
        a, b, _ = g[2][0]
        # Each formal jump pair sums to zero. Classify its component.
        pairs = [(pts[i][k], pts[j][k]) for i, j in links for k in (2, 3)]
        left = {a}
        while True:
            more = {x for pair in pairs if left.intersection(pair) for x in pair}
            if more <= left:
                break
            left |= more
        require(b in left, "negative endpoints")
        omissions.append((2, a))
    c, d, _ = g[2][0 if patch else 1]
    inner = [tuple(x) for x in aux]
    require(len(inner) == 2, "auxiliary knots")
    fourth = [c, *inner, d]
    require(left.isdisjoint(fourth), "two separate groups")
    omissions.extend((2, v) for v in fourth)
    require(
        len(set(omissions)) == len(omissions) and set(omissions) <= set(keys), "omissions"
    )
    keep = [k for k in keys if k not in omissions]
    require(len(keep) == len(links), "square system")
    index = {v: i for i, v in enumerate(keep)}
    rhs = [targets.get(k, []) for k in keep]
    columns = []
    for i, j in links:
        col = []
        for k in range(4):
            r = min(k, 2)
            x, y = pts[i][k], pts[j][k]
            col.append((index.get((r, x)), index.get((r, y)), sub(y, x)))
        columns.append(col)
    checks = [sub(b, a) for a, b in zip(fourth, fourth[1:])]
    checks += [sub(g[1][0][1], g[1][0][0])]
    return columns, rhs, checks, patch


def heights(e, patch):
    if not patch:
        return [Ball(S)]
    one, a, b, c, d = e
    t = (b - a) * Ball(S // 2)
    u = one + a - t
    v = u - c
    return [
        one,
        -u * v.recip(),
        -Ball(3 * S).recip(),
        -u * (-c).recip(),
        -u * (u + v).recip(),
    ]


def verify(sys, low, high):
    cols, goals, checks, patch = sys
    n = len(cols)
    e = endpoints(low, high)
    for z in checks:
        v = evaluate(z, e)
        if v.a <= abs(v.b) + v.r:
            return False
    coeff = heights(e, patch)
    rhs = [
        sum((coeff[j] if sign == 1 else -coeff[j] for j, sign in r), Ball(0)) for r in goals
    ]
    table = {}
    a = [[0] * n for _ in range(n)]
    for j, col in enumerate(cols):
        for x, y, v in col:
            if v not in table:
                table[v] = evaluate(v, e).recip()
            if x is not None:
                a[x][j] += table[v].a
            if y is not None:
                a[y][j] -= table[v].a
    # Approximate inverse and centre. The inequalities below verify them.
    C = inverse(a)
    centre = [z.a for z in rhs]
    slope = [z.b for z in rhs]
    err = [z.r for z in rhs]
    w = [dot(c, centre) // S for c in C]
    if min(w) <= 0:
        return False
    M, f = [], []
    for i, row in enumerate(C):
        p, q, r = [], [], []
        for j, col in enumerate(cols):
            u, v, h = (S * S if i == j else 0), 0, 0
            for x, y, k in col:
                z = (row[x] if x is not None else 0) - (row[y] if y is not None else 0)
                d = table[k]
                u -= z * d.a
                v -= z * d.b
                h += abs(z) * d.r
            p.append(u)
            q.append(v)
            r.append(h)
        M.append([abs(x) + abs(y) + z for x, y, z in zip(p, q, r)])
        # f bounds C b - w + (I-C A)w. Scale S^3 retains all cancellation.
        scalar = S * (dot(row, centre) - S * w[i]) + dot(p, w)
        linear = S * dot(row, slope) + dot(q, w)
        error = S * dot(map(abs, row), err) + dot(r, w)
        f.append(abs(scalar) + abs(linear) + error)
    radius = [0] * n
    for _ in range(40):
        g = [a + dot(row, radius) for row, a in zip(M, f)]
        if all(x < y * S * S for x, y in zip(g, radius)):
            return True
        radius = [101 * x // (100 * S * S) + 1 for x in g]
        if any(x >= y for x, y in zip(radius, w)):
            return False
    return False


def panels(sys, l, h, dep=0):
    try:
        if verify(sys, l, h):
            yield l, h
            return
    except ArithmeticError:
        pass
    require(dep < 18, ("failed panel", l, h))
    m = (l + h) // 2
    yield from panels(sys, l, m, dep + 1)
    yield from panels(sys, m, h, dep + 1)


def check(path):
    def threshold(x):
        D = 100000
        return 36 * x**3 - 48 * x * x * D + 16 * x * D**2 - D**3

    require(threshold(8097) < 0 < threshold(8098), "lower endpoint")
    start, count, bound = 8097, 0, 0
    for j, line in enumerate(Path(path).read_text(encoding="ascii").splitlines(), 1):
        rec = json.loads(line)
        l, h, n, patch, pts, links, _ = rec
        require(l == start, "coverage")
        sys = setup(rec)
        k = sum(1 for _ in panels(sys, l * UNIT, h * UNIT))
        size = len(links) + 3 * patch
        print("PASS", j, l, h, "/100000, segments", size, "panels", k, flush=True)
        count += k
        bound = max(bound, size)
        start = h
    require(start == 50000, "right endpoint")
    print("PASS entire half range", count, "panels, at most", bound, "segments")


if __name__ == "__main__":
    check(Path(__file__).with_name("pairs.dat"))
