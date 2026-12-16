"""A second finite check for the determinant condition, with no solver dependency."""
from itertools import combinations
from math import gcd


def is_bad(n, x, a, y, b, z, c):
    return ((y-x)*(c-a)-(z-x)*(b-a)) % n == 0


def unrestricted(n):
    """Branch on a next residue. Forward masks are built from all earlier pairs."""
    full = (1 << n)-1
    # Shear and translate. The first two values can both be zero.
    # Unit multiplication on the ordinate reduces the nonzero third value.
    units = [i for i in range(n) if gcd(i, n) == 1]
    first = sorted({min(t*j % n for j in units) for t in range(1, n)})
    # Precompute forbidden values using determinants directly. For a pair
    # x->a, y->b translate the coordinates by (x,a) and rotate the mask.
    masks = [[[sum(1 << k for k in range(n) if is_bad(n, 0, 0, dx, dy, u, k))
               for u in range(n)] for dy in range(n)] for dx in range(n)]
    nodes = [0]*(n+1)
    point = [(0, 0), (1, 0)]

    def recurse(dom):
        nodes[len(point)] += 1
        if not dom:
            raise AssertionError(point)
        # Break ties in favor of the largest input.
        x = min(dom, key=lambda j: (dom[j].bit_count(), -j))
        queue = dom[x]
        while queue:
            t = queue & -queue
            queue -= t
            a = t.bit_length()-1
            tables = [masks[(i-x) % n][(b-a) % n] for i, b in point]
            next_dom = {}
            for j in dom:
                if j == x:
                    continue
                bad = 0
                delta = (j-x) % n
                for table in tables:
                    bad |= table[delta]
                available = dom[j] & ~((bad << a) | (bad >> (n-a)))
                if available == 0:
                    break
                next_dom[j] = available
            else:
                point.append((x, a))
                recurse(next_dom)
                point.pop()

    domain = {j: full-1 for j in range(2, n)}
    domain[2] = sum(1 << k for k in first)
    # Force x=2 at the first step. Its domain is a strict minimum.
    assert len(first) < n-1
    recurse(domain)
    print('modulus', n, 'normalized choices', first, 'calls', sum(nodes),
          'deepest', max(i for i,h in enumerate(nodes) if h))


def eleven():
    """Independent check at 33 by testing the compatibility of two rows."""
    q = 11
    standard = tuple(x*x % q for x in range(q))
    parabolas = 0
    disjoint = 0
    survive = 0

    def colorable(row, other):
        # A pair cannot share a mod-3 label if its chord meets the other row.
        adj = [set() for _ in range(q)]
        for x, y in combinations(range(q), 2):
            if any(is_bad(q, x, row[x], y, row[y], t, val)
                   for t, val in enumerate(other)):
                adj[x].add(y)
                adj[y].add(x)
        used = {}

        def search():
            if len(used) == q:
                return True
            x = max((i for i in range(q) if i not in used), key=lambda i: len(adj[i]))
            for k in range(3):
                if all(used.get(j) != k for j in adj[x]):
                    used[x] = k
                    if search():
                        return True
                    del used[x]
            return False

        return search()

    for a in range(1, q):
        for b in range(q):
            for c in range(q):
                parabolas += 1
                other = tuple((a*x*x+b*x+c) % q for x in range(q))
                if any(u == v for u,v in zip(standard, other)):
                    continue
                disjoint += 1
                if colorable(standard, other):
                    survive += 1
                    assert not colorable(other, standard)
    print('modulus 33, parabolas', parabolas, 'disjoint', disjoint,
          'first row 3-colorable', survive, 'both 3-colorable 0')


def exceptions():
    for n, f in [(1, [0]), (2, [0, 1]), (4, [0, 1, 3, 2]),
                 (6, [0, 1, 3, 2, 5, 4]), (8, [0, 1, 3, 7, 5, 4, 2, 6]),
                 (12, [0, 1, 3, 9, 11, 6, 5, 10, 2, 4, 8, 7])]:
        assert sorted(f) == list(range(n))
        assert not any(is_bad(n, x, f[x], y, f[y], z, f[z])
                       for x,y,z in combinations(range(n), 3))
    print('PASS six permutations including 1 and 2')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    exceptions()
    for d in (9, 10, 14, 15, 16, 21, 24):
        unrestricted(d)
    eleven()
    print('PASS eight exclusions')
