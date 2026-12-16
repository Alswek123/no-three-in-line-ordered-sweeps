"""Optional reproduction of the panel inputs. Python standard library only.

The Lean build checks the supplied data directly. This script independently
regenerates those inputs from the same geometry as the two Python checkers.
"""

import json
import math
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
base = here.parent
sys.path.insert(0, str(base))
import complete as orig

P = 10**12
H = P * P
orig.S = H
Box = orig.Ball
zero = Box(0)
records = list(map(json.loads, (base / "pairs.dat").read_text().splitlines()))


def near(n, d):
    return (2 * n + d) // (2 * d)


def by(v, u):
    """An affine enclosure for v/u. PairRatio proves the residual bound."""
    x, y, h = v.a, v.b, v.r
    a, b, r = u.a, u.b, u.r
    lb = abs(a) - abs(b) - r
    if lb <= 0:
        raise ArithmeticError
    c = (H * x) // a
    d = (H * y - b * c) // a
    e = (
        abs(H * x - a * c)
        + abs(H * y - a * d - b * c)
        + abs(b * d)
        + H * h
        + r * (abs(c) + abs(d))
    )
    return Box(c, d, 1 + e // lb)


def ends(l, h):
    """Enclose the four endpoints for all parameters in one closed panel."""
    assert (l + h) % 2 == 0
    a, b = (l + h) // 2, (h - l) // 2
    p = 12 * a * (P - a)
    q = 12 * b * (P - 2 * a)
    r = -12 * b * b
    u = math.isqrt(H * (H + p) // p)
    v = (-H * H * q) // (2 * u * p * p)
    f = u * u - H
    g = 2 * u * v
    i = v * v
    j = (
        abs(p * f - H * H)
        + abs(p * g + q * f)
        + abs(p * i + q * g + r * f)
        + abs(q * i + r * g)
        + abs(r * i)
    )
    k = 12 * (a - b) * (P - a - b) * (u - abs(v))
    if k <= 0:
        raise ArithmeticError
    w = j // k + 1

    def coeff(x, y):
        return Box(x * u, x * v + y * u, abs(x) * w + abs(y) * (abs(v) + w))

    t = Box(P * a, P * b)
    i = Box(H // 2) - coeff(P - a, -b)
    j = Box(H // 2) + coeff(a, b)
    return (Box(H), i - t, i + t, j - Box(H) + t, j + Box(H) - t), (a, b, u, v)


def prep(s, l, h):
    """Return a candidate proof for one panel, or request a subdivision."""
    cols, goals, checks, patch = s
    n = len(cols)
    e, E = ends(l, h)
    for z in checks:
        v = orig.evaluate(z, e)
        if v.a <= abs(v.b) + v.r:
            raise ArithmeticError
    one, a, _, c, _ = e
    if patch:
        t = Box(P * E[0], P * E[1])
        u = one + a - t
        v = u - c
        heights = [one, -by(u, v), -by(one, Box(3 * H)), -by(u, -c), -by(u, u + v)]
    else:
        heights = [one]
    rhs = [
        sum((heights[j] if sign == 1 else -heights[j] for j, sign in g), zero)
        for g in goals
    ]
    mat = [[0] * n for _ in range(n)]
    A = []
    for j, col in enumerate(cols):
        vec = []
        for x, y, v in col:
            d0 = by(one, orig.evaluate(v, e))
            if x is not None:
                mat[x][j] += d0.a
            if y is not None:
                mat[y][j] -= d0.a
            vec.append((n if x is None else x, n if y is None else y, d0))
        A.append(vec)
    B = [(j, n, b) for j, b in enumerate(rhs) if b.a or b.b or b.r]
    # The suggested inverse is not trusted. Every row is tested in Lean.
    try:
        C = [[near(x, P) for x in line] for line in orig.inverse(mat)]
    except ZeroDivisionError:
        raise ArithmeticError
    w = [near(orig.dot(row, [b.a for b in rhs]), H) for row in C]
    if min(w) <= 0:
        raise ArithmeticError
    f, M = [], []

    def mag(z):
        return abs(z.a) + abs(z.b) + z.r

    for i, row in enumerate(C):
        R = row + [0]

        def dot(a, R=R):
            return sum(
                (
                    Box(
                        (R[x] - R[y]) * z.a, (R[x] - R[y]) * z.b, abs(R[x] - R[y]) * z.r
                    )
                    for x, y, z in a
                ),
                zero,
            )

        rhs0 = dot(B)
        res = -Box(P * rhs0.a, P * rhs0.b, P * rhs0.r)
        out = []
        for j, col in enumerate(A):
            z = dot(col)
            res = res + Box(w[j] * z.a, w[j] * z.b, w[j] * z.r)
            out.append(mag(z - Box(P * H if i == j else 0)))
        f.append(mag(res))
        M.append(out)
    # Only the final radii are passed to the formal proof.
    r = [0] * n
    for trial in range(40):
        g = [a + orig.dot(row, r) for row, a in zip(M, f)]
        if all(x < y * H * P for x, y in zip(g, r)):
            return E, A, w, r, C, B
        r = [101 * x // (100 * H * P) + 1 for x in g]
        if any(x >= y for x, y in zip(r, w)):
            break
    raise ArithmeticError


def panels(s, l, h, dep=0):
    try:
        u = prep(s, l, h)
        yield l, h, u
        return
    except ArithmeticError:
        pass
    if dep > 15:
        raise ArithmeticError((l, h))
    m = (l + h) // 2
    yield from panels(s, l, m, dep + 1)
    yield from panels(s, m, h, dep + 1)


def case(i):
    rec = records[i - 1]
    s = orig.setup(rec)
    yield from panels(s, rec[0] * (P // 100000), rec[1] * (P // 100000))


def angle(*args):
    return "⟨" + ",".join(map(str, args)) + "⟩"


def out_grid(i):
    rec = records[i - 1]
    orig.setup(rec)
    _, _, n, patch, pts, links, aux = rec
    pts = [(tuple(x), tuple(y), orig.add(x, y), orig.sub(x, y)) for x, y in pts]
    keys = sorted({(min(2, k), z) for x in pts for k, z in enumerate(x)})
    g = orig.goals(n, patch)
    omit = [(0, g[0][0][0]), (1, g[1][0][0]), (1, g[1][0][1])]
    left = set()
    if not patch:
        aa, _, _ = g[2][0]
        pairs = [(pts[a][k], pts[b][k]) for a, b in links for k in (2, 3)]
        left = {aa}
        while True:
            more = {x for pair in pairs if left.intersection(pair) for x in pair}
            if more <= left:
                break
            left |= more
        omit.append((2, aa))
    c, d, _ = g[2][0 if patch else 1]
    omit.extend((2, v) for v in (c, *map(tuple, aux), d))
    keep = [k for k in keys if k not in omit]
    assert len(keep) == len(links)

    def chan(k, z):
        return (".x", ".y", ".left" if z in left else ".right")[k]

    def e(a, b):
        u, v = pts[a], pts[b]
        assert all((u[k] in left) == (v[k] in left) for k in (2, 3))
        return angle(
            *[angle(*x) for x in [*u[:2], *v[:2]]],
            str(u[2] in left).lower(),
            str(u[3] in left).lower(),
        )

    def block(xs):
        return "[\n  " + ",\n  ".join(xs) + "]"

    return angle(
        n // 2,
        str(bool(patch)).lower(),
        angle(*aux[0]),
        angle(*aux[1]),
        block(angle(chan(k, z), angle(*z)) for k, z in keep),
        block(e(a, b) for a, b in links),
    )


def pack(row):
    a = 0
    for i in reversed(row):
        assert 0 <= i + 10**16 < 10**17
        a = a * 10**17 + i + 10**16
    return a


def advice(u):
    E, _, w, r, C, _ = u
    return angle(
        angle(*E),
        "[\n  "
        + ",\n  ".join(angle(m, r0, pack(row)) for m, r0, row in zip(w, r, C))
        + "]",
    )


def name(i):
    return f"PairData{i:02d}"


def merge(a):
    if len(a) == 1:
        return a[0]
    k = len(a) // 2
    return f"(Tiled.join {merge(a[:k])} {merge(a[k:])})"


def series(i):
    c = list(case(i))
    n = name(i)
    txt = [
        "import PairTiles",
        "open PairTest",
        f"namespace {n}",
        "set_option maxRecDepth 150000",
        "set_option maxHeartbeats 100000000",
        "",
        f"def frame : Grid := {out_grid(i)}",
        "",
        "theorem valid : frame.ok = true := by decide +kernel",
        "",
    ]
    for j, (l, h, u) in enumerate(c):
        txt += [
            f"def p{j} : Panel := {advice(u)}",
            f"theorem tile{j} : Tiled {l} {h} :=",
            f"  Tiled.one frame p{j} valid (by decide +kernel)",
            "",
        ]
    txt += [
        f"theorem certified : Tiled {c[0][0]} {c[-1][1]} :=",
        "  " + merge([f"tile{j}" for j, _ in enumerate(c)]),
        "",
        f"end {n}",
        "",
    ]
    return "\n".join(txt), len(c)


def compare(name, body):
    if (here / (name + ".lean")).read_text(encoding="utf8") != body:
        raise ValueError("generated content differs: " + name)


def generate():
    count = 0
    for i in range(1, 50):
        text, n = series(i)
        count += n
        compare(name(i), text)
    title = "\n".join("import " + name(i) for i in range(1, 50))
    proof = merge([name(i) + ".certified" for i in range(1, 50)])
    body = (
        title
        + "\nopen PairTest\n\ntheorem PairTest.coverage : Coverage :=\n  "
        + proof
        + "\n\n#print axioms PairTest.coverage\n"
    )
    compare("PairData", body)
    print(
        "PASS 49 support patterns,", count, "panels, all 50 generated Lean files match"
    )


if __name__ == "__main__":
    generate()
