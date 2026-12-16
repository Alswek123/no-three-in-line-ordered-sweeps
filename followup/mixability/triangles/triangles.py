"""Uniform laws on a hexagon. All coordinates, areas and weights are rational.
OpenAI Codex, user-directed research. Run with Python >= 3.10, no dependencies.
"""
from fractions import Fraction as Q
from itertools import product


def vertices(a, b, c):
    v = [(a, -b, b-a), (a, c-a, -c), (c-b, b, -c)]
    return v + [tuple(-t for t in p) for p in v]


def opposite(t):
    return tuple(sorted((i+3) % 6 for i in t))


def weights(a, b, c):
    """Map sorted triples of vertex indices to their positive probabilities."""
    r = [Q(a), Q(b), Q(c)]
    u = [sum(r)/2-x for x in r]
    if min(u) <= 0:
        raise ValueError('strict triangle inequalities required')
    L = [1/(x*y) for x, y in zip(r, u)]
    ears = [(0, 4, 5), (0, 1, 2), (0, 1, 5)]  # missing endpoint pair
    one = [(0, 1, 3), (0, 3, 5), (1, 2, 4)]  # only x, y or z respectively
    star = (0, 2, 4)
    p = [Q(0)]*3
    ans = {}

    def put(t, w):
        assert w >= 0 and t not in ans and opposite(t) not in ans
        if w:
            ans[t] = ans[opposite(t)] = w/2
    i = L.index(max(L))
    j, k = (i+1) % 3, (i+2) % 3
    if L[i] <= L[j]+L[k]:
        for h in range(3):
            p[h] = u[(h+1) % 3]*u[(h+2) % 3]*(sum(L)-2*L[h])/2
    else:
        p[k], p[j] = u[i]/r[j], u[i]/r[k]
        put(one[i], 1-(L[j]+L[k])/L[i])
    for t, w in zip(ears, p):
        put(t, w)
    put(star, 1-sum(ans.values()))
    assert 6 <= len(ans) <= 8 and ans[star] > 0
    return ans


def profile(triples, x):
    """One-dimensional density away from the knots by similar triangles."""
    ans = Q(0)
    for (l, m, h), w in triples:
        assert x not in (l, m, h) and l < h
        if l < x < h:
            side = (x-l)/(m-l) if x < m else (h-x)/(h-m)
            ans += 2*w*side/(h-l)
    return ans


def spline(v, w):
    triples = [(sorted(v[i] for i in t), q) for t, q in w.items()]
    knots = sorted(set(v))
    for a, b in zip(knots, knots[1:]):
        u = profile(triples, (2*a+b)*Q(1, 3))
        v1 = profile(triples, (a+2*b)*Q(1, 3))
        yield (a, b, 2*u-v1, 2*v1-u)


def verify(r, w):
    V = vertices(*r)
    assert len(set(V)) == 6
    assert all(sum(p) == 0 for p in V)
    assert sum(w.values()) == 1 and min(w.values()) > 0
    for j, R in enumerate(r):
        v = [p[j] for p in V]
        assert min(v) == -R and max(v) == R
        assert all(l == h == Q(1)/(2*R) for a, b, l, h in spline(v, w))

def central():
    r = (1, 1, Q(1, 2))
    w = weights(*r)
    verify(r, w)
    V = vertices(*r)
    D = [x-y for x, y, z in V]
    cap = list(spline(D, w))
    assert cap == [(-2, Q(-3, 2), 0, Q(24, 49)),
                   (Q(-3, 2), Q(3, 2), Q(37, 147), Q(37, 147)),
                   (Q(3, 2), 2, Q(24, 49), 0)]
    print('PASS central law for |X-Y| with peak', 2*max(max(j, k) for a, b, j, k in cap))
    assert 2*max(max(j, k) for a, b, j, k in cap) < 1
    assert all(w[tuple(sorted((3-i) % 6 for i in t))] == q for t, q in w.items())
    # Choose one representative per interchange orbit. Fold by X >= Y.
    # Only zero sets of area zero are lost on the axis.
    count = 0
    for t, q in w.items():
        if t < tuple(sorted((3-i) % 6 for i in t)):
            count += 1 if min(D[i] for i in t)*max(D[i] for i in t) > 0 else 3
    assert count == 10
    print('PASS up to', count, 'pieces after folding the central part')


if __name__ == '__main__':
    central()
    n = 0
    for u in product(range(1, 13), repeat=3):
        r = [sum(u)-h for h in u]
        verify(r, weights(*r))
        n += 1
    print('PASS three marginal densities for', n, 'ordered examples')
