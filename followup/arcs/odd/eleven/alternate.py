"""Alternate finite check by binary parity masks.

Adapted from the Python proof of the case q+3. Enumerate maximal arcs
by inclusion. There is no maximum-arc exchange test in this program.
Use Python 3.10 or later, standard library only.
"""
from itertools import permutations



def check(size, cap):
    q = 11
    hits = set()
    p = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    p += [(1, a, b) for b in range(q) for a in range(q)
          if (a, b) not in ((0, 0), (1, 1))]
    p += [(0, 1, a) for a in range(1, q)]
    ix = {tuple(t * a % q for a in v): i for i, v in enumerate(p) for t in range(1, q)}
    assert len(ix) == q**3 - 1
    universe = set(range(len(p)))
    rows = [sum(1 << i for i, (a, b, c) in enumerate(p)
                if (a*x + b*y + c*z) % q == 0) for x, y, z in p]
    assert all(r.bit_count() == q + 1 for r in rows)
    assert all((r & s).bit_count() == 1 for r in rows for s in rows if r != s)

    def determinant(i, j, k):
        a, b, c = p[i]
        d, e, f = p[j]
        g, h, u = p[k]
        return (a*(e*u-f*h) - b*(d*u-f*g) + c*(d*h-e*g)) % q

    def remove_orbit(arc, others):
        # Cramer's rule, then rescale coordinates to send d to [1,1,1].
        v = {(i, j, k): determinant(i, j, k) for i, j, k in permutations(arc, 3)}
        assert all(v.values())
        for a, b, c, d in permutations(arc, 4):
            alpha = pow(v[d, b, c], -1, q)
            beta = pow(v[a, d, c], -1, q)
            gamma = pow(v[a, b, d], -1, q)
            tail = [ix[alpha*v[i, b, c] % q, beta*v[a, i, c] % q, gamma*v[a, b, i] % q]
                    for i in arc if i not in (a, b, c, d)]
            others.discard((0, 1, 2, 3, *sorted(tail)))

    def extend(k, odd, pool, room):
        nonlocal nodes
        nodes += 1
        need = size-k
        if not need:
            assert odd.bit_count() == 4*(cap-room)-(size-13)*size
            hits.add(odd.bit_count())
            return
        limit = room-need+1
        available = []
        for i in pool:
            # Twice the increase in cost equals k minus odd lines at i.
            delta = (k - (odd & rows[i]).bit_count()) // 2
            if delta <= limit:
                available.append((delta, i))
        if len(available) < need:
            return
        available.sort()
        total = sum(d for d, i in available[:need])
        for pos in range(len(available) - need + 1):
            if total > room:
                return
            d, i = available[pos]
            later = [v for e, v in available[pos+1:] if e <= room-(need-1)*d]
            if len(later) >= need-1:
                extend(k+1, odd ^ rows[i], later, room-d)
            if pos + need < len(available):
                total += available[pos+need][0] - d

    cost = 0
    layer = {(0, 1, 2, 3)}
    k = 4
    while layer:
        children = set()
        nodes = count = 0
        while layer:
            arc = layer.pop()
            remove_orbit(arc, layer)
            count += 1
            odd = 0
            for i in arc:
                odd ^= rows[i]
            assert odd.bit_count() == k*(q+2-k)
            pool = []
            for i in universe.difference(arc):
                if (odd & rows[i]).bit_count() == k:
                    children.add(tuple(sorted(arc+(i,))))
                else:
                    pool.append(i)
            if k >= max(4, size-cap):
                extend(k, odd, pool, cap)
        assert count == [1,2,15,21,21,5,2,1,1][k-4]
        cost += nodes
        layer = children
        k += 1
    assert k == 13
    print(f'order 11 size {size} budget {cap} visits {cost} odd counts {sorted(hits)}', flush=True)
    return hits


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    for n, budget, expected in ((12, 3, {12}), (13, 4, set()), (14, 9, set()), (16, 17, {16})):
        if check(n, budget) != expected:
            raise ValueError('unexpected spectrum')
    print('PASS alternate check for few odd lines')
