"""Second calculation over the cubic field, using slice values only.
This program uses python-flint and algebra.py. It does not import verify.py.
No floating point operations or approximate inverses are needed.
"""
from functools import lru_cache
from itertools import combinations, pairwise
from math import lcm
from flint import fmpz_mat, nmod_mat
from algebra import K, a, b, q

Z, U = K(0), K(1)


def twice(u, v, w):
    x, y = u
    return (v[0]-x)*(w[1]-y) - (w[0]-x)*(v[1]-y)


def geometry():
    h, k = (q-b)/2, (q+b)/2
    minus = [(Z,b), (Z,a), (1-a,U), (q-1,U), (h,k)]
    plus = [(b,Z), (k,h), (U,q-1), (U,Z)]
    X = sorted({x for x,y in minus+plus})
    Y = sorted({y for x,y in minus+plus})
    result, fan = [], {}
    for corners in [minus, plus]:
        points = set(corners)
        for v, w in zip(corners, corners[1:]+corners[:1]):
            for j, levels in enumerate([X, Y]):
                if v[j] != w[j]:
                    for t in levels:
                        f = (t-v[j])/(w[j]-v[j])
                        if 0 <= f <= 1:
                            points.add(tuple(r+f*(s-r) for r, s in zip(v, w)))
        for x in X:
            for y in Y:
                if all(twice(u,v,(x,y)) <= 0 for u,v in zip(corners, corners[1:]+corners[:1])):
                    points.add((x,y))
        assert len(points) == 19+len(corners)
        for tri in combinations(sorted(points), 3):
            vol = twice(*tri)
            if vol != 0:
                if corners[0] in tri:
                    i, j = sorted(corners.index(x) if x in corners else 99
                                  for x in tri if x != corners[0])
                    if j == i+1:
                        fan[len(result)] = (vol if vol > 0 else -vol)/2
                result.append(tri)
    assert len(result) == 3553 and len(fan) == 5
    return result, fan


def knot(p, i):
    x, y = p
    return (x, y, x+y, x-y)[i]


@lru_cache(None)
def slice_at(t, levels):
    l, m, r = levels
    if t <= l or t >= r:
        return Z
    if t < m:
        return 2*(t-l)/((m-l)*(r-l))
    return 2*(r-t)/((r-m)*(r-l))


def samples(tri):
    for ids in [(0,), (1,), (2,3)]:
        knots = [tuple(tuple(sorted(knot(p, i) for p in t)) for i in ids) for t in tri]
        levels = sorted({x for col in knots for f in col for x in f})
        for l, r in pairwise(levels):
            for t in ((2*l+r)/3, (l+2*r)/3):
                wanted = int(ids != (2,3) or t < -b or t > b)
                yield [sum((slice_at(t, k) for k in col), Z) for col in knots], wanted


def rows(tri, fan):
    # Each row is multiplied by a common positive integer.
    coeff, rhs = [], []
    for eq, target in samples(tri):
        d = 10*len(tri)*target - sum(eq, Z) - 2*len(tri)*sum(
            (w*eq[i] for i,w in fan.items()), Z)
        f = lcm(d.d, *(v.d for v in eq))
        coeff.append([(v.x*(f//v.d), v.y*(f//v.d), v.z*(f//v.d)) for v in eq])
        rhs.append([v*(f//d.d) for v in (d.x,d.y,d.z)])
    assert len(rhs) == 150
    return coeff, rhs


def choose(A):
    # Only suggests equations to use. The Gram solve and all 150 tests are exact.
    p, x = 65537, 8813
    assert (x**3-24*x+14) % p == 0
    M = nmod_mat([[(a+x*b+x*x*c) % p for a,b,c in row] for row in A], p)
    R, r = M.transpose().rref()
    pivots = [next(j for j in range(R.ncols()) if R[i,j] != 0) for i in range(r)]
    assert len(pivots) == 89
    return pivots


def mat(A, rows, cols):
    return [fmpz_mat([[A[i][j][k] for j in cols] for i in rows]) for k in range(3)]


def multiply(A, B):
    a, b, c = A
    d, e, f = B
    top = b*f+c*e
    last = c*f
    return [a*d-14*top, a*e+b*d+24*top-14*last, a*f+b*e+c*d+24*last]


def least_norm(A, b, rows, cols):
    r = len(rows)
    P = mat(A, rows, cols)
    Q = [c.transpose() for c in P]
    C, D, E = multiply(P, Q)
    blocks = [[C, -14*E, -14*D], [D, C+24*E, 24*D-14*E], [E, D, C+24*E]]
    gram = fmpz_mat([sum(t, []) for line in blocks for t in zip(*(M.tolist() for M in line))])
    rhs = fmpz_mat([[b[i][j]] for j in range(3) for i in rows])
    Y, den = gram.solve(rhs).numer_denom()
    assert den > 0 and gram*Y == rhs*den
    y = [fmpz_mat([[Y[r*k+i,0]] for i in range(r)]) for k in range(3)]
    nums = multiply(Q, y)
    assert multiply(P, nums) == [fmpz_mat([[b[i][j]*den] for i in rows]) for j in range(3)]
    return nums, den


def run():
    tris, fan = geometry()
    A, rhs = rows(tris, fan)
    pivots = choose(A)
    active = list(range(len(tris)))
    print('PASS geometry and 150 sample rows', flush=True)
    while True:
        nums, den = least_norm(A, rhs, pivots, active)
        sg = [K(*(int(x[i,0]) for x in nums)).sign() for i in range(len(active))]
        assert 0 not in sg
        print('PASS active', len(active), 'negative', sg.count(-1), flush=True)
        if min(sg) == 1:
            break
        active = [j for j,s in zip(active,sg) if s > 0]
    allrows = range(len(rhs))
    value = multiply(mat(A, allrows, active), nums)
    for i in allrows:
        for j in range(3):
            assert value[j][i,0] == rhs[i][j]*den
    print('PASS all 150 slice identities exactly in the cubic field')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    run()
