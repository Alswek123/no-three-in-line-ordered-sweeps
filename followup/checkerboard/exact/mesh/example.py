"""Recover exact weights and check ordinary projected densities.

For example, 'python -B -S example.py 37 --table' prints all coordinates
and weights in Q(w). The test uses slices rather than principal parts.
"""

import argparse
from itertools import pairwise

from moving import K, catalogue, choose, field, geometry, here, shift, validate
from catalogue import projections, ranges, require, zero, unit


def instantiate(record, h):
    n, i, j, origin, lo, hi, _, indices = record
    require(lo <= h <= hi, "parameter")
    data = geometry(n, i, j, lo != hi)
    step = field(h - origin)
    ts = validate(data, step, step, indices)
    return [tuple(shift(p, data[2][p], step) for p in t) for t in ts]


def area_density(knots, u):
    l, m, r = sorted(knots)
    if not l < u < r:
        return zero
    if u < m:
        return 2 * (u - l) / (m - l) / (r - l)
    return 2 * (r - u) / (r - m) / (r - l)


def equations(ts):
    """Each piece is affine. Check both interior thirds of every span."""
    P = [projections(t) for t in ts]
    for JS, bands in zip(((0,), (1,), (2, 3)), ranges):
        knots = {e for interval in bands for e in interval}
        knots.update(x for col in P for j in JS for x in col[j])
        for l, r in pairwise(sorted(knots)):
            for k in (1, 2):
                u = l + (r - l) * k / 3
                row = {}
                for i, col in enumerate(P):
                    x = sum((area_density(col[j], u) for j in JS), zero)
                    if x != 0:
                        row[i] = x
                yield row, K(int(any(a < u < b for a, b in bands)))


def solve(eq, n):
    """Sparse elimination over the real cubic field."""
    todo = [(dict(r), d) for r, d in eq]
    pivots = []
    while len(pivots) < n:
        # A short equation limits fill-in. Prefer small pivot entries.
        _, k = min((len(r), i) for i, (r, d) in enumerate(todo) if r)
        r, d = todo.pop(k)
        j = min(r, key=lambda j: sum(abs(b).bit_length() for b in r[j].parts()))
        c = r.pop(j).inv()
        r = {k: x * c for k, x in r.items()}
        d *= c
        pivots.append((j, r, d))
        if len(pivots) == n:
            break
        for i, (s, f) in enumerate(todo):
            if j not in s:
                continue
            m = s.pop(j)
            for k, x in r.items():
                z = s.get(k, zero) - m * x
                if z != 0:
                    s[k] = z
                else:
                    s.pop(k, None)
            todo[i] = s, f - m * d
    out = [zero] * n
    for j, r, d in reversed(pivots):
        out[j] = d - sum((z * out[k] for k, z in r.items()), zero)
    return out


def separated(record, h):
    """At a rational crossing the ordinary slice system can lose rank.

    Keep the limiting jump equations for each separately moving knot.
    At most one knot of each individual projected triangle occurs at such
    a level. Across different triangles the jumps add after coalescence.
    """
    n, i, j, origin, lo, hi, _, indices = record
    if lo == hi:
        return []
    pts, _, velocity = geometry(n, i, j, True)
    step = field(h - origin)
    entries = {}
    for col, ids in enumerate(indices):
        T = tuple(pts[k] for k in ids)
        U = tuple(shift(p, velocity[p], step) for p in T)
        V = tuple(velocity[p] for p in T)
        for k, (X, D) in enumerate(zip(projections(U), projections(V))):
            for level, speed in set(zip(X, D)):
                entries.setdefault((min(k, 2), level), {}).setdefault(speed, []).append(
                    (col, sorted(X))
                )
    extra = []
    for (k, level), groups in entries.items():
        if len(groups) == 1:
            continue
        for v, terms in groups.items():
            jumps, slopes = {}, {}
            for col, (l, m, r) in terms:
                # Density and slope just inside the two ends of a hat.
                left = 2 / (r - l) / (m - l) if m > l else zero
                right = -2 / (r - l) / (r - m) if r > m else zero
                jump = grad = zero
                if level == l:
                    if l == m:
                        jump += 2 / (r - l)
                    grad += left
                if level == m:
                    grad += right - left
                if level == r:
                    if m == r:
                        jump -= 2 / (r - l)
                    grad -= right
                if jump != 0:
                    jumps[col] = jumps.get(col, zero) + jump
                if grad != 0:
                    slopes[col] = slopes.get(col, zero) + grad
            target = sum(int(level == l) - int(level == r) for l, r in ranges[k])
            extra.append(
                ({c: x for c, x in jumps.items() if x != 0}, K(target if v == 0 else 0))
            )
            extra.append(({c: x for c, x in slopes.items() if x != 0}, zero))
    return extra


def compute(ts, record, h):
    eq = list(equations(ts)) + separated(record, h)
    weights = solve(eq, len(ts))
    require(sum(weights) == unit and all(x > 0 for x in weights), "probabilities")
    for row, t in eq:
        require(sum((v * weights[j] for j, v in row.items()), zero) == t, "slices")
    return weights


def construct(n, file=here / "grids.dat"):
    d, h = choose(n)
    for rec in catalogue(file):
        den, i, j, origin, l, r, _, _ = rec
        if d is not None and d == den and l == r:
            require(n % den == 0, "subgrid")
            ts = instantiate(rec, origin)
            return ts, compute(ts, rec, origin)
        if d is None and l < r and l <= h <= r:
            require((n * h).denominator == 1, "subgrid")
            ts = instantiate(rec, h)
            return ts, compute(ts, rec, h)
    raise ValueError("no record")


def audit(file=here / "grids.dat"):
    count = checks = 0
    for rec in catalogue(file):
        n, i, j, h, lo, hi, m, rows = rec
        for u in sorted({lo, (lo + hi) / 2, hi}):
            ts = instantiate(rec, u)
            compute(ts, rec, u)
            count += 1
            checks += len(ts)
        print(f"PASS reference {i}/{n}, {len(rows)} triangles", flush=True)
    print(f"PASS exact density reconstructions {count}, positive weights {checks}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, default=37)
    parser.add_argument("--table", action="store_true")
    parser.add_argument("--audit", action="store_true")
    opts = parser.parse_args()
    if opts.audit:
        audit()
        return
    ts, wt = construct(opts.n)
    if opts.table:
        for prob, t in zip(wt, ts):
            entries = (prob, *[v for pt in t for v in pt])
            print(*(i for x in entries for i in x.parts()))
    else:
        print(f"PASS n={opts.n}, {len(ts)} triangles, exact weights and densities")


if __name__ == "__main__":
    main()
