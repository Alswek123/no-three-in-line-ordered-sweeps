"""Strict obstruction to the uniform-area dictionary on the fifths grid."""

from itertools import islice, pairwise

from catalogue import clipped, peel, projections, ranges, require, terms, zero

# Two entries per open knot span. Read the density at the left
# endpoint from inside the span (s+), then at the right endpoint (t-).
# Coordinate order F, G, negative H, positive H, increasing spans.
price = (
    -66,
    163,
    0,
    -14,
    0,
    18,
    0,
    1116,
    0,
    -993,
    0,
    135,
    0,
    51,
    156,
    412,
    0,
    0,
    0,
    346,
    0,
    202,
    -43,
    -130,
    0,
    -29,
    -65,
    0,
    0,
    34,
    -49,
    0,
    0,
    -55,
    -55,
    159,
    0,
    0,
    0,
    7,
    134,
    0,
    0,
    293,
    0,
    277,
    0,
    170,
    -17,
    -68,
    0,
    -144,
    0,
    -98,
    -34,
    -85,
    0,
    0,
    0,
    28,
    14,
    11,
    43,
    49,
    0,
    6,
    0,
    -72,
    0,
    -123,
    -163,
    -107,
    -85,
    -117,
    -244,
    529,
    0,
    -344,
    0,
    8,
    93,
    40,
    0,
    136,
    0,
    59,
    -81,
    451,
    0,
    -358,
    0,
    195,
    66,
    0,
    0,
    97,
    0,
    19,
    19,
    43,
    0,
    29,
    0,
    0,
    -55,
    -152,
    0,
    -166,
    0,
    -79,
    -428,
    -538,
)


def tariff(atoms):
    knots = [set() for _ in range(3)]
    for atom in atoms:
        for i, p in enumerate(projections(atom)):
            knots[min(i, 2)].update(p)
    ret = [[], [], []]
    it = iter(price)
    count = []
    for k, bands in enumerate(ranges):
        for l, r in bands:
            points = sorted(x for x in knots[k] if l <= x <= r)
            require(points[0] == l and points[-1] == r, "endpoints")
            count.append(len(points) - 1)
            for x, y in pairwise(points):
                for s in (x, y):
                    c = next(it)
                    if c:
                        ret[k].append((x, y, s, c))
    require(next(it, None) is None and count == [15, 15, 6, 20], "table")
    return ret


def evaluate(knots, rates):
    """Each open span carries an affine density. The side of a jump matters."""
    l, m, h = sorted(knots)
    require(l < h, "constant projection")
    total = zero
    for left, right, s, c in rates:
        if right <= l or left >= h:
            continue
        require(l <= left < right <= h and not left < m < right, "span")
        if right <= m:
            value = 2 * (s - l) / (m - l) / (h - l)
        else:
            value = 2 * (h - s) / (h - m) / (h - l)
        require(value >= 0, "hat density")
        total += c * value
    return total


def verify():
    atoms = list(islice(terms(peel(clipped(5))[0]), 0, None, 3))
    require(len(atoms) == 2744, "dictionary")
    rates = tariff(atoms)
    costs = {}
    bills = []
    for atom in atoms:
        score = zero
        for i, p in enumerate(projections(atom)):
            k = min(i, 2)
            key = (k, tuple(sorted(p)))
            if key not in costs:
                costs[key] = evaluate(key[1], rates[k])
            score += costs[key]
        bills.append(score)
    best = min(bills)
    require(sum(price) == 551 and best > 581, "uniform-area separation")
    print("PASS 2744 uniform triangles, 112 limits, target 551, each score > 581")
    print("Minimum (coefficients of 1, w, w^2 followed by denominator)", best.parts())


if __name__ == "__main__":
    verify()
