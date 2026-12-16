"""Two exact primal and dual witnesses for the clipped grid with n=5.

The two 130-column bases are in optima.dat. Recompute all prices and
probabilities over Q(w), check every row and every reduced cost.
"""

from functools import lru_cache

from catalogue import (
    K,
    a,
    b,
    q,
    zero,
    unit,
    density,
    here,
    require,
    projections,
    clipped,
    terms,
    peel,
    poles,
    old_spaces,
)
from example import solve


def derivatives(triple):
    """Scaled jumps of a quadratic projection from open-span interpolation.

    Keys 1,2,3 stand for -[f'']/6, [f']/6, -[f]/3, with [f] = right - left.
    Interpolate at relative positions 1/4, 1/2, 3/4 of each span.
    """
    levels = sorted(set(triple))
    out = {}
    for l, r in zip(levels, levels[1:]):
        h = (r - l) / 4
        x, y, z = (density(triple, l + i * h) for i in (1, 2, 3))
        grad = (z - x) / (2 * h)
        curvature = (x - 2 * y + z) / (h * h)
        for u, s in ((l, 1), (r, -1)):
            d = -s * 2 * h
            value = y + grad * d + curvature * d * d / 2
            for j, coeff in enumerate(
                (-curvature / 6, (grad + curvature * d) / 6, -value / 3), 1
            ):
                out[u, j] = out.get((u, j), zero) + s * coeff
    return {key: v for key, v in out.items() if v != 0}


@lru_cache(None)
def column(knots):
    direct = derivatives(knots)
    other = {(u, m): v for u, m, v in poles([knots[0], *knots]) if v != 0}
    require(direct == other, "jump identity")
    return direct


def dictionary():
    triangles = list(terms(peel(clipped(5))[0]))
    keys = [
        (min(i, 2), x, j)
        for i, part in enumerate(old_spaces(triangles))
        for x in sorted(part)
        for j in range(1, 1 + part[x])
    ]
    index = {key: i for i, key in enumerate(keys, 1)}
    require(len(keys) == len(index) == 146 and len(triangles) == 8232, "counts")
    cols = []
    for t in triangles:
        v = {0: unit}
        for i, P in enumerate(projections(t)):
            for (u, j), x in column(P).items():
                r = index[min(i, 2), u, j]
                v[r] = v.get(r, zero) + x
        cols.append({j: x for j, x in v.items() if x != 0})
    target = [unit] + [zero] * len(keys)
    for k, l, r in [(0, zero, unit), (1, zero, unit), (2, -a, -b), (2, b, q)]:
        target[index[k, l, 3]] = -unit / 3
        target[index[k, r, 3]] = unit / 3

    # These rows determine a candidate. The final check uses every row.
    def omit(key):
        i, x, j = key
        if i < 2:
            return x == 0 or (x == 1 and j == 3)
        return x in (-a, b, q)

    rows = [0] + [r for r, key in enumerate(keys, 1) if not omit(key)]
    require(len(rows) == 130, "row set")
    print(
        "PASS all 8232 profiles by slice derivatives and pole coefficients", flush=True
    )
    return cols, target, rows


def average(cols):
    v = {}
    for col in cols:
        for i, x in col.items():
            v[i] = v.get(i, zero) + x
    return {j: d / len(cols) for j, d in v.items() if d != 0}


def check(cols, target, rows, basis, cost):
    n = len(rows)
    require(
        len(basis) == len(set(basis)) == n
        and min(basis) >= 0
        and max(basis) < len(cols),
        "basis",
    )
    matrix = [
        {j: cols[s][i] for j, s in enumerate(basis) if i in cols[s]}
        for i in range(len(target))
    ]
    primal = solve([(matrix[i], target[i]) for i in rows], n)
    require(all(x >= 0 for x in primal) and sum(primal) == 1, "primal signs")
    for row, rhs in zip(matrix, target):
        require(
            sum((x * primal[j] for j, x in row.items()), zero) == rhs, "full equations"
        )

    equations = [
        ({j: cols[s][i] for j, i in enumerate(rows) if i in cols[s]}, cost[s])
        for s in basis
    ]
    dual = solve(equations, n)
    y = [zero] * len(target)
    for i, price in zip(rows, dual):
        y[i] = price
    value = sum((x * cost[s] for x, s in zip(primal, basis)), zero)
    require(
        value == sum((x * d for x, d in zip(y, target)), zero), "equality of objectives"
    )
    tight = 0
    for col, c in zip(cols, cost):
        slack = c - sum((x * y[j] for j, x in col.items() if y[j] != 0), zero)
        require(slack >= 0, "dual inequality")
        tight += int(slack == 0)
    return value, {i: x for i, x in zip(basis, primal) if x > 0}, tight


def verify():
    cols, target, rows = dictionary()
    lines = (here / "optima.dat").read_text(encoding="ascii").splitlines()
    first, second = [list(map(int, line.split())) for line in lines]
    n = len(cols)
    value, solution, tight = check(
        cols + [average(cols)], target, rows, first, [zero] * n + [-unit]
    )
    require(
        K(753151862701) / 10**13 < -value < K(753151862702) / 10**13
        and solution[n] == -value
        and len(solution) == 130
        and tight == 1752,
        "maximum common mass",
    )
    print("PASS maximal common component in (0.0753151862701, 0.0753151862702)")
    print(
        "129 marked terms plus the common component, all 8233 costs checked", flush=True
    )

    uniform = [average(cols[i : i + 3]) for i in range(0, n, 3)]
    value, solution, tight = check(
        cols + uniform, target, rows, second, [unit] * n + [zero] * len(uniform)
    )
    require(
        K(276596653681) / 10**13 < value < K(276596653682) / 10**13
        and len(solution) == 124
        and tight == 153,
        "minimum nonuniform mass",
    )
    marked = sum(s < n for s in solution)
    require(marked == 58, "split")
    print("PASS minimal marked component in (0.0276596653681, 0.0276596653682)")
    print("58 marked and 66 uniform terms, all 10976 costs checked")


if __name__ == "__main__":
    verify()
