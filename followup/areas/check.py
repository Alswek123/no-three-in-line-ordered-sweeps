"""Arithmetic checks for Areas.tex. Run python -B -S check.py without -O."""
from itertools import combinations, product
from random import Random

if not __debug__:
    raise SystemExit("rerun without -O")


def area(a, b, c):
    return a[0]*(b[1]-c[1]) + b[0]*(c[1]-a[1]) + c[0]*(a[1]-b[1])


def check_cap(pts, modulus):
    assert len(pts) == len(set(pts))
    values = [area(*t) for t in combinations(pts, 3)]
    assert all(v % modulus for v in values)
    return values


def examples():
    small = {
        2: [(0,0),(0,1),(1,0),(1,1)],
        4: [(0,0),(0,1),(1,0),(1,2),(2,1),(2,2)],
        6: [(0,0),(0,4),(4,3),(2,1),(1,4),(5,0),(1,5),(5,5)],
        10: [(0,0),(0,6),(6,0),(6,1),(2,3),(4,3),
             (1,4),(7,6),(9,4),(7,7),(3,1),(3,7)]
    }
    for m, pts in small.items():
        assert len(pts) == m+2
        values = check_cap(pts, m)
        for d in (2, 3, 4, 6, 30):
            lifted = [(x, x+d*y) for x, y in pts]
            assert check_cap(lifted, m*d) == [d*v for v in values]
        print("exception", m, "size", len(pts), "triples", len(values))
    count = total = 0
    for p in range(3, 102, 2):
        if any(p % k == 0 for k in range(2, p)):
            continue
        d = min(set(range(p)) - {x*x % p for x in range(p)})
        pts = [(0, 0)]
        for t in range(p):
            y = pow(t*t-d, -1, p)
            pts.append((t*y % p, y))
        assert len(pts) == p+1
        total += len(check_cap(pts, p))
        count += 1
    print("odd primes through 101", count, "triples", total)


def seven():
    # Enumerate ALL affine points satisfying the conic equation.
    blocks = {}
    for t in range(2, 7):
        blocks[t] = {10*x+y for x, y in product(range(2, 7), repeat=2)
                     if x != y and (x*y-t*y-(1-t)*x) % 7 == 0}
        assert len(blocks[t]) == 4
    assert blocks == {2:{34,45,53,62}, 3:{24,46,52,63}, 4:{23,32,56,65},
                      5:{25,36,42,64}, 6:{26,35,43,54}}

    def line(a, b, c):
        return area(*(divmod(z, 10) for z in (a, b, c))) % 7 == 0

    bad = {(2,3):(46,63,34), (2,4):(34,45,23), (2,5):(42,64,53),
           (2,6):(53,62,26), (3,4):(24,63,32), (3,6):(52,63,26),
           (4,5):(36,42,23), (4,6):(32,65,43), (5,6):(36,64,43)}
    assert set(bad) == set(combinations(blocks, 2)) - {(3,5)}
    for (r,s), triple in bad.items():
        assert len(set(triple)) == 3 and set(triple) <= blocks[r] | blocks[s]
        assert line(*triple)
    assert not any(line(*t) for t in combinations(blocks[3] | blocks[5], 3))
    table = ["-5353", "3-335", "55-33", "355-5", "5353-"]
    for x, row in enumerate(table, 2):
        for y, entry in enumerate(row, 2):
            if x != y:
                assert any(line(a,b,10*x+y) for a,b in combinations(blocks[int(entry)],2))
    print("order seven", len(blocks), "blocks,", len(bad), "excluded pairs, 20 covered sites")


def eight():
    base = ((0,0), (2,0), (0,2))
    pts = [t for t in product(range(8), repeat=2)
           if all(area(a,b,t) % 8 for a,b in combinations(base,2))]

    def shade(t):
        return t[0] % 2, t[1] % 2

    pairs = 0
    for p,q in combinations(pts,2):
        if not all(area(a,p,q) % 8 for a in base):
            continue
        if shade(p) != shade(q):
            continue
        assert shade(p) != (0,0)
        assert all((u-v) % 4 == 0 for u,v in zip(p,q))
        others = {shade(t) for t in pts if shade(t) != (0,0) and area(p,q,t) % 8}
        assert len(others) <= 1 and shade(p) not in others
        pairs += 1
    assert pairs > 0
    print("modulo eight",len(pts),"candidates,",pairs,"same-colour compatible pairs")


def polynomial():
    # Check the two summation identities on random lifts and hole sets,
    # without assuming these samples are caps.
    rng = Random(83)
    count = 0
    for p in [5, 7, 11, 13, 17, 19]:
        m = p*p
        for h in range(p-1):
            pts = [(a+p*rng.randrange(p), b+p*rng.randrange(p))
                   for a,b in product(range(p), repeat=2)]
            holes = rng.sample(pts, h)
            total = 0
            for u,v in [(1,b) for b in range(p)] + [(0,1)]:
                def dot(t):
                    return u*t[0]+v*t[1]
                deri = [0]*(p-2-h) + [p-1]
                for r in holes:
                    w = dot(r)
                    deri = [(x-w*y) % m for x,y in zip([0]+deri, deri+[0])]
                assert len(deri) == p-1
                coeff = [0]+[c*pow(i,-1,m) % m for i,c in enumerate(deri,1)]
                def poly(c, z):
                    a = 0
                    for b in reversed(c):
                        a = (a*z+b) % m
                    return a
                assert coeff[-1] == 1
                assert all(poly(deri, dot(r)) % p == 0 for r in holes)
                assert (p*sum(poly(coeff,t) for t in range(p))+p) % m == 0
                lhs = sum(poly(coeff,dot(t)) for t in pts)
                rhs = sum((z-z%p)*poly(deri,z%p) for z in map(dot,pts)) - p
                assert (lhs-rhs) % m == 0
                total += lhs
                count += 1
            assert total % m == 0
    print("sampled normal sums",count)


if __name__ == "__main__":
    examples()
    seven()
    eight()
    polynomial()
    print("PASS arithmetic checks")
