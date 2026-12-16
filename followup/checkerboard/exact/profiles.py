"""Dimension and exact rank of the 120 marked-triangle projection profiles.

Run 'python profiles.py' beside the original exact certificate (Dec 2026).
No numerical linear algebra or third-party libraries. The spline check and
the moment minor are computed separately. The latter uses moments.py only.
"""
from collections import Counter
from math import isqrt
from pathlib import Path

from check import read, require
from slices import projections, equations, ranges
import moments

source = Path(__file__).with_name('triangles.txt')


def spaces(triangles):
    total = 0
    for name, ids, components in zip(('T', 'V', 'pooled'), ((0,), (1,), (2, 3)), ranges):
        mult = Counter()
        for triangle in triangles:
            proj = projections(triangle)
            for i in ids:
                # The first (marked) vertex occurs twice. Take the largest
                # multiplicity in a single component of a single atom.
                mult |= Counter((proj[i][0], *proj[i]))
        require(all(any(l <= x <= r for l, r in components) for x in mult), 'outside support')
        for l, r in components:
            m = [mult[x] for x in sorted(mult) if l <= x <= r]
            require(mult[l] == mult[r] == 3 and max(m) <= 3, 'endpoints and degrees')
            dim = sum(m) - 3
            print(name, len(m), 'knots, multiplicities', ''.join(map(str, m)),
                  'sum', sum(m), 'dimension', dim)
            total += dim
    require(total == 124, 'dimension')
    print('Unconstrained dimension', total, 'minus four moment identities =', total-4)


def prime_root(p, w):
    require(p > 1 and all(p % i for i in range(2, isqrt(p)+1)), 'not prime')
    require((w**3 - 24*w + 14) % p == 0, 'root')


def slice_rank(triangles, p, w):
    prime_root(p, w)

    def reduce(u):
        x, y, z, d = u.parts()
        return (x + w*y + w*w*z) * pow(d, -1, p) % p

    pivots = {}
    count = 0
    for row, _ in equations(triangles):
        count += 1
        v = [reduce(u) for u in row]
        for i in range(len(v)):
            c = v[i]
            if c == 0:
                continue
            if i not in pivots:
                inv = pow(c, -1, p)
                pivots[i] = [x*inv % p for x in v]
                break
            v = [(x-c*y) % p for x, y in zip(v, pivots[i])]
    print('Slice matrix', count, 'by', len(triangles), 'rank', len(pivots),
          'at (p,w) =', (p, w))
    require(count == 168 and len(pivots) == 120, 'slice rank')


def moment_det(p, w):
    prime_root(p, w)
    atoms, _ = moments.load_table(source)
    # moments.py multiplies all vertex coordinates by 90 and uses t=w-4.
    t = w-4

    def seq(v, n):
        # Complete homogeneous polynomials h_j in the four scaled knots.
        r = [1] + [0]*(n-1)
        for x, y, z in v:
            u = (x + y*t + z*t*t) % p
            for j in range(1, n):
                r[j] = (r[j] + u*r[j-1]) % p
        return r

    def row(x, y):
        u, v = seq(x, 31), seq(y, 33)
        h = seq(map(moments.plus, x, y), 60)
        l = seq(map(moments.minus, x, y), 60)
        return [*u, *v[1:], *((a+b) % p for a, b in zip(h[3:], l[3:]))]

    mat = [row(x, y) for _, x, y in atoms]
    require(len(mat) == 120 and all(len(r) == 120 for r in mat), 'minor size')
    det = 1
    for i in range(len(mat)):
        j = next(s for s in range(i, len(mat)) if mat[s][i])
        if j != i:
            mat[i], mat[j] = mat[j], mat[i]
            det = -det
        det = det*mat[i][i] % p
        inv = pow(mat[i][i], -1, p)
        x = [k*inv % p for k in mat[i]]
        for j in range(i+1, len(mat)):
            factor = mat[j][i]
            if factor:
                mat[j] = [(r-factor*s) % p for r, s in zip(mat[j], x)]
    print('Scaled moment determinant', det, 'at (p,w) =', (p, w))
    return det


if __name__ == '__main__':
    triangles, masses = read(source)
    print(len(triangles), 'marked triangles,', len(set(map(frozenset, triangles))),
          'distinct unmarked triangles')
    spaces(triangles)
    slice_rank(triangles, 10007, 182)
    require(moment_det(10007, 182) == 5732, 'minor 1')
    require(moment_det(10039, 988) == 4043, 'minor 2')
    print('PASS full rank for the supplied support')
