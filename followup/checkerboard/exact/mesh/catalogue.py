"""Which clipped grids can supply the required triangle profiles?

All coordinates, tests and comparisons use Q(w). No solver is required.
The second test of the n=3 obstruction uses the existing density formula.
"""

import sys
from collections import Counter
from itertools import combinations, pairwise
from math import comb
from pathlib import Path

here = Path(__file__).resolve().parent
parent = here.parent
sys.path.insert(1, str(parent))
from algebra import K, a, b, q
from check import read, require
from slices import density, projections, ranges

zero, unit = K(0), K(1)
sides = ((-a, -b), (b, q))
axes = ((1, 0), (0, 1), (1, 1), (1, -1))


def polygon(n, side):
    """All intersections of two boundary/grid lines in the given polygon."""
    l, h = side
    lines = [(i, j, K(k) / n) for i, j in axes[:2] for k in range(n + 1)]
    lines += [(1, 1, b), (1, 1, q), (1, -1, l), (1, -1, h)]
    out = set()
    for (i, j, u), (k, m, v) in combinations(lines, 2):
        d = i * m - j * k
        if not d:
            continue
        x, y = (m * u - j * v) / d, (i * v - k * u) / d
        if 0 <= x <= 1 and 0 <= y <= 1 and b <= x + y <= q and l <= x - y <= h:
            out.add((x, y))
    return sorted(out)


def clipped(n):
    return [polygon(n, s) for s in sides]


def peel(groups):
    """Remove an extreme coordinate not shared by the other polygon.

    Its target density continues as the same polynomial across that knot.
    All terms incident with the extreme live on one side. Their combined
    density vanishes on the other side, hence on a whole neighborhood.
    """
    history = []
    while True:
        drop = [set(), set()]
        for j, group in enumerate(groups):
            for axis in (0, 1):
                for extreme in (min, max):
                    if not group:
                        continue
                    x = extreme(v[axis] for v in group)
                    if x in (0, 1) or any(v[axis] == x for v in groups[1 - j]):
                        continue
                    drop[j].update(v for v in group if v[axis] == x)
        if not any(drop):
            return groups, history
        history.append(drop)
        groups = [[v for v in g if v not in d] for g, d in zip(groups, drop)]


def terms(groups):
    """Lexicographic vertex order. For each sorted triple try marks 0,1,2."""
    for group in groups:
        for p, r, s in combinations(group, 3):
            x, y = p
            u, v = r
            z, h = s
            if (x - z) * (v - h) == (u - z) * (y - h):
                continue
            yield p, r, s
            yield r, p, s
            yield s, p, r


def canonical(atom):
    p, r, s = atom
    return p, min(r, s), max(r, s)


def poles(knots):
    """Coefficients of (z-u)^(-j) in the four-factor transform."""
    for u, j in Counter(knots).items():
        require(j <= 3, "constant projection")
        ds = [1 / (u - v) for v in knots if v != u]
        c = unit
        for d in ds:
            c *= d
        yield u, j, c
        if j >= 2:
            yield u, j - 1, -sum(ds) * c
        if j == 3:
            yield u, 1, c * ds[0] * ds[0]


def power(x, n):
    return x if n == 1 else x * x if n == 2 else x * x * x


def tail(knots, s):
    """Probability that the projection exceeds s, by divided differences."""
    return sum(
        (
            c * comb(3, j - 1) * power(u - s, 4 - j)
            for u, j, c in poles([knots[0], *knots])
            if u > s
        ),
        zero,
    )


def integral(knots, s):
    """The same quantity by exact integration on each open knot span."""
    edges = sorted(set([s] + [x for x in knots if x > s]))
    total = zero
    for l, r in pairwise(edges):
        if r <= min(knots):
            continue
        t = (r - l) / 4
        x, y, z = (density(knots, l + i * t) for i in (1, 2, 3))
        total += (r - l) * (2 * x - y + 2 * z) / 3
    return total


# For each projection use strict upper tails at the cut j/30.
prices = (
    ((9, 5), (20, -16)),
    ((2, 5), (9, 4), (10, 17)),
    ((-19, -4), (-3, 16), (13, 27), (16, -9), (34, -6)),
)


def bill(atom):
    total = zero
    for i, knots in enumerate(projections(atom)):
        for j, c in prices[min(i, 2)]:
            s = K(j) / 30
            v = tail(knots, s)
            require(0 <= v <= 1 and v == integral(knots, s), "tail computation")
            total += c * v
    return total


def bill_target():
    return sum(
        c * max(zero, r - max(l, K(j) / 30))
        for group, p in zip(ranges, prices)
        for j, c in p
        for l, r in group
    )


def old_spaces(data):
    """Maximum knot multiplicity in any projection, split into four intervals."""
    maxima = [Counter(), Counter(), Counter()]
    for atom in data:
        for j, x in enumerate(projections(atom)):
            m = maxima[min(j, 2)]
            for k, v in Counter([x[0], *x]).items():
                m[k] = max(m[k], v)
    return [
        Counter({k: v for k, v in m.items() if l <= k <= r})
        for m, g in zip(maxima, ranges)
        for l, r in g
    ]


def dimensions(spaces):
    result = []
    for tab, (l, r) in zip(spaces, [*ranges[0], *ranges[1], *ranges[2]]):
        require(tab[l] == tab[r] == 3 and max(tab.values()) == 3, "end conditions")
        result.append(sum(tab.values()) - 3)
    return result


def quotient(small, big):
    for j, (prior, full) in enumerate(zip(small, big)):
        require(all(full[t] >= d for t, d in prior.items()), "containment")
        for t in sorted(full):
            for d in range(prior[t] + 1, full[t] + 1):
                yield min(j, 2), t, d


def vector(atom, keys):
    signs = [{} for _ in range(3)]
    for i, proj in enumerate(projections(atom)):
        v = signs[min(i, 2)]
        for k, j, c in poles([proj[0], *proj]):
            v[k, j] = v.get((k, j), zero) + c
    return [signs[i].get((x, m), zero) for i, x, m in keys]


def signs(data, keys):
    # Indices into the complete surviving list, starting from zero.
    def get(t, allow):
        x = vector(data[t], keys)
        require(
            all(j in allow or v == 0 for j, v in enumerate(x)),
            "outside the indicated plane",
        )
        return x

    done = set()

    def line(j, p, n):
        done.add(j)
        require(get(p, done)[j] > 0 > get(n, done)[j], ("opposite rays", j))

    line(0, 4440, 4497)
    line(1, 4442, 4498)
    line(3, 4876, 8004)
    line(4, 4451, 4636)
    line(6, 9, 168)
    line(8, 4927, 7954)
    line(9, 574, 4398)
    done.update([2, 7])
    x, y, z = (get(i, done) for i in (7101, 7122, 5167))
    require(x[2] > 0 and y[2] > 0 and z[2] < 0, "three rays")
    require(x[7] / x[2] < z[7] / z[2] < y[7] / y[2], "slope order")
    line(5, 2600, 2258)
    require(done == set(range(len(keys))), "all coordinates covered")


def verify():
    catalogues = {}
    for n, expected in [
        (3, (14, 13, 1782, 12, 11, 1101)),
        (4, (18, 17, 4137, 14, 13, 1842)),
        (5, (25, 24, 12120, 22, 21, 8232)),
    ]:
        groups = clipped(n)
        reduced, hist = peel(groups)
        atoms = list(terms(reduced))
        counts = (
            *map(len, groups),
            sum(1 for _ in terms(groups)),
            *map(len, reduced),
            len(atoms),
        )
        require(counts == expected, ("totals", n))
        print(
            "grid",
            n,
            counts[:3],
            "to",
            counts[3:],
            "deletions",
            [sum(map(len, d)) for d in hist],
        )
        catalogues[n] = reduced, atoms
    for n in (1, 2):
        for p, r in zip(clipped(n), clipped(4)):
            require(set(p) <= set(r), "nested grid")
    require(
        max(x + y for g in catalogues[4][0] for x, y in g) == K(3) / 2 < q,
        "upper endpoint",
    )
    print("PASS grids 1, 2, 4 fail by the upper endpoint")
    target = bill_target()
    least = min(map(bill, catalogues[3][1]))
    require(target == K(999, 40, -20, 15), "target price")
    require(least == K(272167802, 114269, 204353, 5440500), "minimum price")
    require(least > target + K(1) / 40, "strict separation")
    print("PASS grid 3, 1101 scores, 16515 tails by two methods, gap above 1/40")
    atoms = catalogues[5][1]
    old, _ = read(parent / "triangles.txt")
    support = set(atoms)
    require(
        len(support) == len(atoms) and all(canonical(x) in support for x in old),
        "old list",
    )
    small, big = old_spaces(old), old_spaces(atoms)
    require(dimensions(small) == [31, 33, 15, 45], "old space")
    require(dimensions(big) == [35, 35, 16, 48], "new space")
    keys = list(quotient(small, big))
    require(
        len(keys) == 10 and not any(any(z != 0 for z in vector(x, keys)) for x in old),
        "quotient",
    )
    signs(atoms, keys)
    print(
        "PASS grid 5 contains the original terms, dimensions",
        dimensions(small),
        dimensions(big),
    )
    print("PASS 19 columns span the ten extra coordinates as a cone")
    print(
        "Use the original rank and positive weights for the conclusion about all 8232 columns."
    )


if __name__ == "__main__":
    verify()
