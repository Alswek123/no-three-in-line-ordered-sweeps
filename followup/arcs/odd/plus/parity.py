"""Second exhaustive check for prime orders 11 and 13.

Use python -B -S parity.py. The only imports are from the standard library.
Extension costs are recomputed from the XOR of incidence rows. No exchange
test is used and arcs are generated a layer at a time by removing orbits.
"""
from itertools import permutations
from sys import argv


def check(q, cap):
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
        need = q+3-k
        if not need:
            assert odd.bit_count() == 4*(cap-room)-(q+3)
            raise ValueError(('example', q, odd.bit_count()))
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
            if k >= q+3-cap:
                extend(k, odd, pool, cap)
        print(f'q={q} k={k} arcs={count} visits={nodes}', flush=True)
        layer = children
        k += 1
    print(f'Exhausted all arc layers for q={q} cost at most {cap}', flush=True)


if __name__ == '__main__':
    for prime in (map(int, argv[1:]) if len(argv) > 1 else (11, 13)):
        if prime not in (5, 7, 11, 13, 17, 19):
            raise ValueError('choose a supported prime order')
        check(prime, prime-2)
