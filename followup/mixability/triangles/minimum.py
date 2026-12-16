"""Exhaust short supports in the six-vertex triangle dictionary."""
from math import gcd, lcm
from itertools import combinations
from triangles import Q, vertices, verify, weights


def columns(r):
    """Endpoint densities normalized by target, followed by mass and means."""
    p = vertices(*r)
    for t in combinations(range(6), 3):
        row = []
        for j, R in enumerate(r):
            L = [p[i][j] for i in t]
            for e in (-R, R):
                # The normalized endpoint limit of a triangle with that edge.
                row.append(Q(4*e, 3*e-sum(L)) if L.count(e) == 2 else Q(0))
        row.extend([Q(1), sum(p[i][0] for i in t), sum(p[i][1] for i in t)])
        yield t, row


def integer(x):
    d = lcm(*(v.denominator for v in x))
    return tuple(int(v*d) for v in x)


def eliminate(a, b, j):
    """Project a along b to the zero-j plane. All rescalings positive."""
    if a[j] == 0:
        return a
    u = abs(b[j])
    v = a[j] if b[j] > 0 else -a[j]
    r = [u*x-v*y for x, y in zip(a, b)]
    d = gcd(*r)
    return tuple(z//d for z in r) if d > 1 else tuple(r)


def search(r, bound):
    data = list(columns(r))
    ids = [t for t, _ in data]
    # Adjoin the identity to track exact linear combinations.
    a = [integer(row+[int(i == k) for k in range(20)])
         for i, (_, row) in enumerate(data)]
    rhs = (1,)*7+(0,)*22
    visited = [0]*(bound+1)
    spans = [0]*(bound+1)
    hits = []

    def descend(used, remaining, target):
        k = len(used)
        visited[k] += 1
        if not any(target[:9]):
            # The target is in the current span, hence has a unique expansion.
            spans[k] += 1
            if max(target[9:]) <= 0:
                d = -sum(target[9:])
                mix = {ids[i]: Q(-target[9+i], d) for i in used if target[9+i]}
                verify(r, mix)
                hits.append(mix)
            return
        if k == bound:
            return
        for n, (index, col) in enumerate(remaining):
            piv = next((j for j in range(9) if col[j]), None)
            if piv is None:
                continue
            tail = [] if k+1 == bound else [
                (i, eliminate(c, col, piv)) for i, c in remaining[n+1:]]
            descend(used+[index], tail, eliminate(target, col, piv))
    descend([], list(enumerate(a)), rhs)
    print('radii', r, 'through', bound, 'visited', visited, 'first spans', spans,
          'nonnegative', len(hits))
    return hits


if __name__ == '__main__':
    r = (10, 9, 2)
    verify(r, weights(*r))
    assert not search(r, 7)
    print('PASS eight is sharp in the six-vertex dictionary')
    hits = search((2, 2, 1), 7)
    assert hits and min(map(len, hits)) == 7
    print('PASS seven is sharp at ratio 2 to 2 to 1')
