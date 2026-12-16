"""Build the point sets and count all line parities directly in small prime planes."""
from collections import Counter
from itertools import combinations
from math import comb
from jump import endpoints, gap


def pencil(p, point):
    """Bits for y=mx+b, then the verticals, then the line at infinity."""
    if point is None:
        return sum(1 << i for i in range(p*p, p*p+p+1))
    x, y = point
    return (1 << (p*p+x)) | sum(1 << (m*p+(y-m*x) % p) for m in range(p))


def build(p, n, D, g, V):
    v = next(i for i in range(V+1) if endpoints(n, i)[1] >= D)
    u = n-v
    need = (endpoints(n, v)[1]-D)//2
    T = [pow(g, i, p) for i in range(v)]
    pairs = Counter(-x*y % p for x, y in combinations(T, 2))
    chosen = []
    for y, size in pairs.most_common():
        if need >= size:
            chosen.append(y)
            need -= size
    assert need == 0 and len(chosen) <= u
    rest = [y for y in range(p) if y not in pairs]+[None]
    pos = chosen+rest[:u-len(chosen)]
    R = [(x, x*x % p) for x in T]+[None if y is None else (0, y) for y in pos]
    assert len(set(R)) == len(R) == n
    mask = 0
    for P in R:
        mask ^= pencil(p, P)
    assert mask.bit_count() == n*p+n % 2-2*D
    return mask


def constructions():
    total = 0
    for p in [3, 5, 7, 11, 13, 17, 23, 31, 37, 43]:
        g = next(x for x in range(2, p) if len({pow(x, i, p) for i in range(p-1)}) == p-1)
        count = 0
        for n in range(4, p+2):
            V = min(n-1, (p+1)//2, p+4-n)
            for D in range(0, endpoints(n, V)[1]+1, 2):
                if not gap(n, D):
                    build(p, n, D, g, V)
                    count += 1
        total += count
        print('p', p, 'constructions', count)
    print('Direct weight checks', total)


def exhaustive(p, max_n):
    infinity = 1 << (p*p+p)
    masks = [pencil(p, (x, y)) for x in range(p) for y in range(p)]
    masks.append(pencil(p, None))
    masks.extend(infinity | (((1 << p)-1) << (p*m)) for m in range(p))
    assert len(set(masks)) == p*p+p+1
    assert all((a & b).bit_count() == 1 for a, b in combinations(masks, 2))
    for n in range(4, max_n+1):
        weights = set()
        for group in combinations(masks, n):
            parity = 0
            for x in group:
                parity ^= x
            weights.add(parity.bit_count())
        V = min(n-1, (p+1)//2, p+4-n)
        expected = {n*p+n % 2-2*D for D in range(0, endpoints(n, V)[1]+1, 2)
                    if not gap(n, D)}
        # Any n points on a conic attain the endpoint even if V<n-1.
        arc = [(x, x*x % p) for x in range(p)]+[None]
        parity = 0
        for P in arc[:n]:
            parity ^= pencil(p, P)
        assert parity.bit_count() == n*(p+2-n)
        expected.add(parity.bit_count())
        assert weights == expected
        print('p', p, 'n', n, 'sets', comb(len(masks), n), 'weights', sorted(weights))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    constructions()
    exhaustive(3, 4)
    exhaustive(5, 6)
    exhaustive(7, 5)
    for h in (3, 5, 7, 11, 13, 17, 19, 23):
        n = h*h+h
        D = (h+1)*(h*h-1)//2
        assert gap(n, D) == (h+1)//2
    print('PASS eight subplane examples after deleting one point')
