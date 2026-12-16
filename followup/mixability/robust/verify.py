"""Exact finite prefixes of the even-base Cantor coupling on pages 9-10.
The proof for all depths is mathematical. This checks the conditional laws,
the change of probabilities and the carry identity at each tested depth.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q

signs = (-1, 1)


def split(state, j):
    c, t, rows = state
    width = 1 << (j-1)
    assert c in signs and 0 <= t < width
    counts = Counter(rows)
    high, low = (width, 0) if c == 1 else (0, width)
    a = sum(v for w, v in counts.items() if (w//width)*width == high)
    d = len(rows)-a
    assert sorted((a, d)) == [(len(rows)-1)//2, (len(rows)+1)//2]
    return counts, high+t, low+t, a, d


def audit(b, law, j):
    n = b+1
    delta = Q(1, n*b**(j-1))
    assert sum(law.values()) == 1
    seen = defaultdict(Q)
    for (c, t, rows), p in law.items():
        assert p > 0 and len(rows) == n
        carry = 0
        hist = 0
        for col in range(j-1, -1, -1):
            if carry:
                hist = 2*hist + int(carry == -1)
            carry = b*carry + sum(2*((w >> col) & 1)-1 for w in rows)
            assert carry in signs
        assert (carry, hist) == (c, t)
        for w, num in Counter(rows).items():
            seen[c, w] += num*p/n
    for s in signs:
        for w in range(1 << j):
            first = 2*(w >> (j-1))-1
            assert seen[s, w] == (1+delta*s*first)/(1 << (j+1))
            if s == 1:
                assert seen[s, w]+seen[-s, w] == Q(1, 1 << j)


def advance(b, law, j):
    n = b+1
    p = Q(n, 2*b)
    delta = Q(1, n*b**(j-1))
    D = (b-1)*delta/(1 << j)
    denom = defaultdict(Q)
    for state, mass in law.items():
        counts, x, y, a, d = split(state, j)
        denom[state[:2]] += 2*mass*counts[x]*counts[y]/(a*d)
    for s in signs:
        for t in range(1 << (j-1)):
            assert denom[s, t] >= Q(1, 2*b)**(j-1)
    result = defaultdict(Q)
    marked = defaultdict(Q)
    for state, mass in law.items():
        c, t, rows = state
        counts, x, y, a, d = split(state, j)
        shift = D*counts[x]*counts[y]/(a*d*denom[c, t])
        probs = {w: Q(k, n) for w, k in counts.items()}
        if shift:
            probs[x] += shift
            probs[y] -= shift
        assert sum(probs.values()) == 1
        base = [w*2 + int(c == -1) for w in rows]
        suffix = t*2 + int(c == -1)
        result[-c, suffix, tuple(sorted(base))] += mass*(1-p)
        for w, v in probs.items():
            assert 0 <= v <= Q(2*counts[w], n)
            if v:
                new = base[:]
                new[rows.index(w)] ^= 1
                result[c, suffix, tuple(sorted(new))] += mass*p*v
                marked[c, w] += 2*mass*v
    for s in signs:
        for w in range(1 << j):
            first = 2*(w >> (j-1))-1
            assert marked[s, w] == (1+b*delta*s*first)/(1 << j)
    return result


def run(b, depth):
    assert b >= 4 and b % 2 == 0
    n = b+1
    law = {(s, 0, (0,)*((n-s)//2)+(1,)*((n+s)//2)): Q(1, 2) for s in signs}
    visited = []
    for j in range(1, depth+1):
        audit(b, law, j)
        visited.append(len(law))
        if j < depth:
            law = advance(b, law, j)
    print('PASS base', b, 'order', n, 'depth', depth, 'states', visited, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for b, d in [(4, 8), (6, 7), (8, 6), (10, 5), (18, 5), (100, 3)]:
        run(b, d)
