"""Deterministic construction on the projections of the nine corners.
Python 3.10 or later. All certificates are derived from the polygons.
Use python -B -S verify.py. Optional --csv writes decimal approximations.
"""
from collections import Counter
from itertools import combinations
from functools import lru_cache
from algebra import K, a, b, q, w
import sys

zero, one = K(0), K(1)
axes = ((1, 0), (0, 1), (1, 1), (1, -1))
bands = ((-a, -b), (b, q))
intervals = ((zero, one), (zero, one)) + bands


def det(p, u, v):
    return (u[0]-p[0])*(v[1]-p[1])-(u[1]-p[1])*(v[0]-p[0])


def polygon(xcuts, ycuts, l, h):
    lines = [(1, 0, x) for x in xcuts] + [(0, 1, y) for y in ycuts]
    lines.extend([(1, 1, b), (1, 1, q), (1, -1, l), (1, -1, h)])
    pts = set()
    for (i, j, s), (k, t, u) in combinations(lines, 2):
        d = i*t-j*k
        if d:
            x, y = (s*t-j*u)/d, (i*u-k*s)/d
            if 0 <= x <= 1 and 0 <= y <= 1 and l <= x-y <= h and b <= x+y <= q:
                pts.add((x, y))
    return sorted(pts)


def hull(pts):
    def side(seq):
        out = []
        for p in seq:
            while len(out) >= 2 and det(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]
    return side(pts) + side(reversed(pts))


def catalogue():
    orig = [polygon([zero, one], [zero, one], *k) for k in bands]
    X, Y = [sorted(set(c)) for c in zip(*sum(orig, []))]
    assert list(map(len, orig)) == [5, 4] and len(X) == len(Y) == 7
    groups = [polygon(X, Y, *k) for k in bands]
    assert list(map(len, groups)) == [24, 23]
    tris = [t for group in groups for t in combinations(group, 3) if det(*t) != 0]
    area = {}
    for poly in orig:
        h = hull(poly)
        assert len(h) == len(poly)
        for i in range(2, len(h)):
            t = h[0], h[i-1], h[i]
            area[tuple(sorted(t))] = det(*t)/2
    assert len(tris) == 3553 and len(area) == 5 and set(area) <= set(tris)
    assert all(x > 0 for x in area.values())
    return tris, area


def partfrac(i, levels):
    # Partial fractions of 1 / product(z-level), allowing a repeated root.
    m = Counter(levels)
    assert max(m.values()) <= 2
    for x, count in m.items():
        k = i if i < 2 else (2 if x < 0 else 3)
        factor = one
        for y in levels:
            if y != x:
                factor /= x-y
        yield (k, x, count), factor
        if count == 2:
            yield (k, x, 1), -factor*factor


def profile(t):
    v = {}
    for i, (r, s) in enumerate(axes):
        for key, u in partfrac(i, [r*x+s*y for x, y in t]):
            v[key] = v.get(key, zero) + u
    return {k: x for k, x in v.items() if x != 0}


def system(tris, area):
    raw = [profile(t) for t in tris]
    allkeys = set().union(*raw)
    assert len(allkeys) == 101
    extra = min(x for i, x, m in allkeys if i == 3 and b < x < q and m == 1)
    def omit(i, x, m):
        if i == 0:
            return x == 0
        if i == 1:
            return x == 0 or (x == 1 and m == 1)
        if i == 2:
            return x == -a
        return x in (b, q) or (x == extra and m == 1)
    keys = [k for k in sorted(allkeys) if not omit(*k)]
    assert len(keys) == 89
    loc = {k: i for i, k in enumerate(keys)}
    B = {(i, x, 2): s*one/2 for i, (l, r) in enumerate(intervals)
         for x, s in ((l, -1), (r, 1))}
    assert B.keys() <= allkeys
    rhs = [10*len(tris)*B.get(k, zero) for k in keys]
    cols = []
    for t, v in zip(tris, raw):
        col = {loc[k]: z for k, z in v.items() if k in loc}
        cols.append(col)
        fixed = 1+2*len(tris)*area.get(t, zero)
        for i, z in col.items():
            rhs[i] -= fixed*z
    return cols, rhs

# Every value t converted to an integer c below satisfies |S*t-c| < 1.
S = 1 << 224
D = 1 << 448


def bracket():
    l, h = 4*D, 5*D
    while h-l > 1:
        i = (l+h)//2
        if i**3-24*i*D*D+14*D**3 < 0:
            l = i
        else:
            h = i
    assert K(l)/D < w < K(h)/D
    return l, h


lo, hi = bracket()


@lru_cache(None)
def enc(v):
    x, y, z, d = v.parts()
    l = x*D*D + min(y*lo, y*hi)*D + min(z*lo**2, z*hi**2)
    h = x*D*D + max(y*lo, y*hi)*D + max(z*lo**2, z*hi**2)
    u = d*D*D
    t = (S*(h+l)+u)//(2*u)
    assert (t-1)*u < S*l <= S*h < (t+1)*u
    return t


def inverse(G):
    # Only a proposal. Certify the result by multiplying back in the original scale.
    r = len(G)
    A = [[z//S for z in row]+[int(i == j)*S for j in range(r)]
         for i, row in enumerate(G)]
    for i in range(r):
        h = A[i][i]
        assert h > 0
        A[i] = pivot = [(x*S)//h for x in A[i]]
        for j, row in enumerate(A):
            if j != i and row[i]:
                k = row[i]
                A[j] = [x-(k*y)//S for x, y in zip(row, pivot)]
    return [row[r:] for row in A]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def update(G, col, sign):
    for i, u in col.items():
        for j, v in col.items():
            G[i][j] += sign*u*v


def certify(G, n, M, h):
    # Integer G approximates S^2 A A^t. The entrywise error is at most e.
    # Integer h approximates S times the exact residual. Each error is < 1.
    r = len(h)
    e = n*(2*M+1)
    V = inverse(G)
    L = max(sum(map(abs, row)) for row in V)
    defect = max(sum(abs((S**3 if i == j else 0)-dot(row, col))
                     for j, col in enumerate(G)) for i, row in enumerate(V))
    assert 2*(defect+r*L*e) < S**3
    Y = [dot(row, h)//S for row in V]
    Y1 = sum(map(abs, Y))
    R = max(abs(z*S*S-dot(row, Y)) for z, row in zip(h, G)) + S*S + e*Y1
    # The exact solution u to (A A^t) u = d has
    # ||u - Y/S||_inf <= 2 L R / S^4. So every extra
    # scaled weight differs from its integer dot product / S^2 by at most
    # Y1/S^2 + r (M+1) 2 L R / S^5.
    err = Y1*S**3 + 2*r*(M+1)*L*R
    assert err*10**24 < S**5
    return Y


def run(cols, rhs):
    n, r = len(cols), len(rhs)
    C = [{i: enc(z) for i, z in col.items()} for col in cols]
    M = max(abs(z) for col in C for z in col.values())
    h = [enc(z) for z in rhs]
    G = [[0]*r for i in range(r)]
    for col in C:
        update(G, col, 1)
    pool = list(range(n))
    history = []
    while True:
        Y = certify(G, len(pool), M, h)
        vals = {i: sum(z*Y[j] for j, z in C[i].items()) for i in pool}
        assert min(map(abs, vals.values()))*10**12 > S**2
        bad = [i for i in pool if vals[i] < 0]
        history.append(len(pool))
        print('PASS round', len(history), 'active', len(pool),
              'negative', len(bad), 'rank', r, flush=True)
        if not bad:
            return vals, history
        pool = [i for i in pool if vals[i] > 0]
        for i in bad:
            update(G, C[i], -1)


def write_csv(path, tris, area, vals):
    import csv
    def dec(v):
        return format(enc(v)/S, '.16g')
    with open(path, 'w', encoding='utf8', newline='') as f:
        out = csv.writer(f)
        out.writerow(['x0', 'y0', 'x1', 'y1', 'x2', 'y2', 'probability'])
        for i, t in enumerate(tris):
            den = 10*len(tris)
            p = (1+vals.get(i, 0)/(S*S))/den + enc(area.get(t, zero))/(5*S)
            out.writerow([dec(z) for pt in t for z in pt] + [format(p, '.16g')])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    tris, area = catalogue()
    print('PASS 5+4 corners, 7+7 lines, 24+23 points,', len(tris), 'triangles')
    vals, hist = run(*system(tris, area))
    print('PASS all signs and Gram inverses. Errors below 10^-24 in scaled weights.')
    print('PASS minimum triangle probability >= 1/' + str(10*len(tris)))
    print('PASS density at least 1/5 on both polygons, almost everywhere.')
    if len(sys.argv) == 3 and sys.argv[1] == '--csv':
        write_csv(sys.argv[2], tris, area, vals)
