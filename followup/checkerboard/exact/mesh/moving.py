"""Verify nonnegative uniform-area solutions on all grids with n >= 6.

Standard library, Python 3.10 or later. The floating-point inverse is a
proposal only. All successful tests are inequalities on integers or Q(w).
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from catalogue import K, a, b, q, axes, peel, projections, require, sides, unit, zero

here = Path(__file__).resolve().parent


def field(t):
    return K(t.numerator) / t.denominator


def geometry(den, i, j, moving):
    """Return the sorted point table at the reference grid and its velocities.

    Moving grids use the lines h, 2h, 1-2h and 1-h on each axis.
    The two diagonal strip boundaries do not move. Points are intersections
    of two independent lines, throughout their whole range of validity.
    """
    require(0 < i < j and 2 * j < den and (not moving or j == 2 * i), "cuts")
    line_indices = [0, i, j, den - j, den - i, den]
    speeds = [0, 1, 2, -2, -1, 0] if moving else [0] * 6
    grid = [
        (x, y, K(k) / den, d) for x, y in axes[:2] for k, d in zip(line_indices, speeds)
    ]
    groups, speed = [], {}
    for l, r in sides:
        lines = grid + [(1, 1, b, 0), (1, 1, q, 0), (1, -1, l, 0), (1, -1, r, 0)]
        points = set()
        for (x, y, t, e), (u, v, s, f) in combinations(lines, 2):
            det = x * v - u * y
            if det == 0:
                continue
            p, z = (v * t - y * s) / det, (x * s - u * t) / det
            if 0 <= p <= 1 and 0 <= z <= 1 and b <= p + z <= q and l <= p - z <= r:
                pt = p, z
                points.add(pt)
                dp = (K(v * e - y * f) / det, K(x * f - u * e) / det)
                require(speed.setdefault(pt, dp) == dp, "ambiguous velocity")
        groups.append(sorted(points))
    left, right = peel(groups)[0]
    return left + right, len(left), speed


def shift(p, d, step):
    return p[0] + d[0] * step, p[1] + d[1] * step


def area(T):
    (x, y), (u, v), (p, r) = T
    return (x - p) * (v - r) - (y - r) * (u - p)


def validate(data, lo, hi, indices):
    """Endpoint and quadratic Bernstein checks for affine motions."""
    points, split, speed = data
    triangles = []
    for row in indices:
        i, j, k = row
        require(0 <= i < j < k < len(points) and (k < split or i >= split), "indices")
        l, r = sides[int(i >= split)]
        T = tuple(points[u] for u in row)
        ends = []
        for step in lo, hi:
            Z = [shift(p, speed[p], step) for p in T]
            for x, y in Z:
                require(
                    0 <= x <= 1 and 0 <= y <= 1 and b <= x + y <= q and l <= x - y <= r,
                    "strip",
                )
            ends.append(area(Z))
        mid = area([shift(p, speed[p], (lo + hi) / 2) for p in T])
        c, d = ends
        require(c * d > 0 and c * (4 * mid - c - d) > 0, "orientation")
        triangles.append(T)
    require(len(set(triangles)) == len(triangles), "duplicate")
    return triangles


def entry_list(T, speed, lo, hi):
    """Principal parts of 1 / prod(z-x_i). Each entry is a sign divided
    by one or two affine factors. A pair (u,du) denotes u+du*(h-h0).
    """
    for i, (P, V) in enumerate(zip(projections(T), projections([speed[p] for p in T]))):
        side = i if i < 2 else 2 + int(P[0] > 0)
        knots = list(zip(P, V))
        for u, m in Counter(knots).items():
            diff = [(u[0] - x, u[1] - y) for x, y in knots if (x, y) != u]
            require(
                1 <= m <= 2 and all((d + e * lo) * (d + e * hi) > 0 for d, e in diff),
                "projection collision",
            )
            yield (side, u, m), 1, diff
            if m == 2:
                yield (side, u, 1), -1, diff * 2


def matrix(T, speed, lo, hi):
    """Discard dependent equations using the moments at infinity."""
    entries = [list(entry_list(t, speed, lo, hi)) for t in T]
    poles = {key for col in entries for key, _, _ in col}
    endpoints = [(zero, unit), (zero, unit), (-a, -b), (b, q)]
    require(
        all(
            (i, (u, zero), m) in poles
            for i, ends in enumerate(endpoints)
            for u in ends
            for m in (1, 2)
        ),
        "endpoint poles",
    )
    aux = min(u for i, u, m in poles if i == 3 and u not in ((b, zero), (q, zero)))

    def omit(key):
        i, u, m = key
        if i < 2:
            return u == (zero, zero) or (u == (unit, zero) and m == 2)
        if i == 2:
            return u == (-a, zero)
        return u in ((b, zero), (q, zero)) or (u == aux and m == 1)

    keys = [p for p in sorted(poles) if not omit(p)]
    index = {key: i for i, key in enumerate(keys, 1)}
    require(1 + len(keys) == len(T), "square system")
    second = index[2, (-b, zero), 2]
    cols = [
        [(0, 1, [])] + [(index[k], s, f) for k, s, f in col if k in index]
        for col in entries
    ]
    return cols, second


# A dyadic enclosure for w. Every comparison is made with integers.
S = 1 << 76
S2 = S * S
denom = 1 << 210


def lower_root():
    l, r = 4 * denom, 5 * denom
    while r - l > 1:
        x = (l + r) // 2
        if x**3 - 24 * x * denom**2 + 14 * denom**3 < 0:
            l = x
        else:
            r = x
    return l


L = lower_root()


def scaled(t):
    """Return an integer within 1 of S*t, using w in [L,L+1]/denom."""
    a, b, c, d = t.parts()
    v = a * denom**2 + b * L * denom + c * L**2
    radius = abs(b) * denom + abs(c) * (2 * L + 1)
    x = (2 * v * S + d * denom**2) // (2 * d * denom**2)
    require(abs(S * v - x * d * denom**2) + S * radius <= d * denom**2, "precision")
    return x


def expansion(factors, sign, center, half):
    """Quadratic series in t, |t| <= 1, with a rigorous remainder bound."""
    c = K(sign)
    ds = [zero, zero]
    for i, (base, slope) in enumerate(factors):
        mid = base + slope * center
        c = c / mid
        ds[i] = -slope * half / mid
    u, v = ds
    h = u if u >= 0 else -u
    k = v if v >= 0 else -v
    require(h < 1 and k < 1, "convergence")
    rem = 1 / ((1 - h) * (1 - k)) - (1 + h + k + h * h + h * k + k * k)
    r = scaled((c if c > 0 else -c) * rem)
    # Three coefficient roundoffs and one for the remainder.
    return scaled(c), scaled(c * (u + v)), scaled(c * (u * u + u * v + v * v)), r + 4


def proposal(data):
    """Approximate inverse of the midpoint. No accuracy assumption is used."""
    n = len(data)
    A = [[0.0] * n + [float(i == j) for j in range(n)] for i in range(n)]
    for j, col in enumerate(data):
        for i, x, _, _, _ in col:
            A[i][j] += x / S
    for k in range(n):
        t = max(range(k, n), key=lambda i: abs(A[i][k]))
        A[k], A[t] = A[t], A[k]
        d = A[k][k]
        pivot = [x / d for x in A[k]]
        for i, row in enumerate(A):
            y = row[k]
            if y and i != k:
                A[i] = [x - y * z for x, z in zip(row, pivot)]
        A[k] = pivot
    return [[round(x * S) for x in r[n:]] for r in A]


def errors(C, data):
    """Coefficients and remainder for I - C M. The scale is S^2."""
    table = []
    for i, r in enumerate(C):
        row = []
        for j, col in enumerate(data):
            p, u, v, w = (S2 if i == j else 0), 0, 0, 0
            for k, x, y, z, e in col:
                c = r[k]
                p -= c * x
                u -= c * y
                v -= c * z
                w += abs(c) * e
            row.append((p, u, v, w))
        table.append(row)
    return table


def panel(columns, second, left, right):
    """Check a positive box for the fixed point x = C b + (I-C M) x."""
    center, half = (left + right) / 2, (right - left) / 2
    memo = {}
    data = []
    for col in columns:
        a = []
        for k, s, f in col:
            key = s, tuple(f)
            if key not in memo:
                memo[key] = expansion(f, s, center, half)
            a.append((k, *memo[key]))
        data.append(a)
    C = proposal(data)
    E = errors(C, data)
    # x0 + t*x1 approximates the solution. Units for weights are 1/(2*S).
    x0 = [2 * r[0] + r[second] for r in C]
    x1 = [sum(u * x for (_, u, _, _), x in zip(row, x0)) // S2 for row in E]
    lower = [x - abs(y) for x, y in zip(x0, x1)]
    if min(lower) <= 1:
        return False
    R, W = [], []
    for i, row in enumerate(E):
        a, b, c, d, e = 0, -S2 * x1[i], 0, 0, 0
        bound = []
        for (p, u, v, w), x, y in zip(row, x0, x1):
            a += p * x
            b += u * x + p * y
            c += v * x + u * y
            d += v * y
            e += w * (abs(x) + abs(y))
            bound.append(abs(p) + abs(u) + abs(v) + w)
        R.append(abs(a) + abs(b) + abs(c) + abs(d) + e)
        W.append(bound)
    # Search for a strictly invariant box. Failure only calls for subdivision.
    radii = [1] * len(E)
    for _ in range(48):
        need = [
            (r + sum(a * y for a, y in zip(row, radii))) // S2 + 1
            for row, r in zip(W, R)
        ]
        if all(t <= y for t, y in zip(need, radii)):
            return True
        radii = [max(y, t + t // 12) for y, t in zip(radii, need)]
        if any(y >= l for y, l in zip(radii, lower)):
            return False
    return False


FULL = (Fraction(2, 13), Fraction(1, 6))
SHORT = (Fraction(10, 59), Fraction(7, 41))
FIXED = (7, 8, 9, 10, 11, 15, 17, 23, 29)


def catalogue(file=here / "grids.dat"):
    lines = iter(file.read_text(encoding="ascii").splitlines())
    for line in lines:
        kind, den, i, j, *params = line.split()
        n, r, s = int(den), int(i), int(j)
        origin = Fraction(r, n)
        if kind == "range":
            low, high, count = params
            lo, hi, parts = Fraction(low), Fraction(high), int(count)
            require(0 < lo < hi < Fraction(1, 4) and parts > 0, "range")
        else:
            require(kind == "fixed" and not params, "record")
            lo, hi, parts = origin, origin, 1
        rows = [tuple(map(int, item.split(","))) for item in next(lines).split()]
        yield n, r, s, origin, lo, hi, parts, rows


def choose(n):
    """Select moving cuts k/n, 2k/n or a fixed table on a divisor of n."""
    require(n >= 6, "need at least six divisions")
    k = n // 6
    if Fraction(k, n) >= FULL[0]:
        return None, Fraction(k, n)
    if SHORT[0] <= Fraction(k + 1, n) <= SHORT[1]:
        return None, Fraction(k + 1, n)
    for d in FIXED:
        if n % d == 0:
            return d, None
    raise ValueError(("uncovered grid", n))


def verify(file=here / "grids.dat"):
    # Write n=6k+j. For n >= 60, k >= 10 >= 2j, hence k/n >= 2/13.
    for d in range(6, 60):
        choose(d)
    fixed, intervals = [], []
    records = count = largest = 0
    for n, i, j, h, left, right, m, rows in catalogue(file):
        moving = left != right
        if moving:
            intervals.append((left, right))
        else:
            fixed.append(n)
        data = geometry(n, i, j, moving)
        lo, hi = field(left - h), field(right - h)
        triangles = validate(data, lo, hi, rows)
        columns, second = matrix(triangles, data[2], lo, hi)
        for u in range(m):
            start, end = lo + (hi - lo) * u / m, lo + (hi - lo) * (u + 1) / m
            require(panel(columns, second, start, end), ("failed box", n, i, j, u))
        desc = f"[{left}, {right}]" if moving else f"n={n}"
        print(f"PASS {desc}  triangles={len(rows)}  panels={m}", flush=True)
        records += 1
        count += m
        largest = max(largest, len(rows))
    require(sorted(fixed) == list(FIXED), "fixed coverage")
    for start, end in FULL, SHORT:
        reach = start
        for l, r in sorted(intervals):
            if l <= reach < r:
                reach = r
        require(reach >= end, "interval coverage")
    print(
        f"PASS {records} supports on {count} closed panels, at most {largest} triangles"
    )
    print("PASS selection for all n >= 6")


if __name__ == "__main__":
    verify()
