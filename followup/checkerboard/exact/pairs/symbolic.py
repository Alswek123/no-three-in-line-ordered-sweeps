"""Independent algebraic check of the two-interval classification.

Requires python-flint. Run python -B symbolic.py in the directory containing
pairs.dat. No interval library or floating-point linear algebra is used.

Poly denotes Z[t]. A pair (p,q) denotes p+q*h with h^2=W and h>0.
Rows are generated from the full list of segments, including the corner.
The proposed weights are checked against every polynomial identity anew.
"""

import json
from functools import reduce
from pathlib import Path

from flint import fmpz_poly as Poly

T = Poly([0, 1])
U = 12 * T * (1 - T)
W = U * (U + 1)
Z = Poly()
O = Poly([1])
zero = (Z, Z)
one = (O, Z)


def neg(s):
    return -s[0], -s[1]


def add(s, t):
    return s[0] + t[0], s[1] + t[1]


def sub(s, t):
    return s[0] - t[0], s[1] - t[1]


def mult(s, t):
    return s[0] * t[0] + W * s[1] * t[1], s[0] * t[1] + s[1] * t[0]


def scale(k, s):
    return k * s[0], k * s[1]


def exact(a, b):
    q, r = divmod(a, b)
    if not r.is_zero():
        raise ArithmeticError("not divisible")
    return q


def divide(s, t):
    # Exact division in Z[t,h], h^2 = W.
    if s == zero or t == one:
        return s
    if t[1].is_zero():
        return exact(s[0], t[0]), exact(s[1], t[0])
    a, b = t
    c, d = mult(s, (a, -b))
    z = a * a - b * b * W
    return exact(c, z), exact(d, z)


def prod(factors):
    return reduce(mult, factors, one)


def total(vs):
    return reduce(add, vs, zero)


def tag(s):
    return tuple(map(int, s[0].coeffs())), tuple(map(int, s[1].coeffs()))


def degree(s):
    return max(s[0].degree(), s[1].degree() + 2 if s[1] != Z else -1)


def build(rec):
    # A common scale n*U turns coordinates into polynomials.
    l, r, n, patch, vertices, links, aux = rec
    K = n * U
    unity = (K, Z)
    half = 6 * T * (1 - T)
    a = (n * half * (1 - 2 * T), n * (T - 1))
    b = add(a, (2 * T * K, Z))
    c = (n * half * (2 * T - 1), n * T)
    d = add(c, (2 * (1 - T) * K, Z))

    def parse(v):
        i, j, k, h, m = v
        # v_0/n + (v_1 A + v_2 B + v_3 C + v_4 D)/n
        return total(
            [
                scale(z, x)
                for z, x in zip(
                    (i, j, k, h, m),
                    [
                        (U, Z),
                        (half * (1 - 2 * T), T - 1),
                        (half * (1 + 2 * T), T - 1),
                        (half * (2 * T - 1), T),
                        (half * (3 - 2 * T), T),
                    ],
                )
            ]
        )

    vertices = [(parse(x), parse(y)) for x, y in vertices]
    links = links[:]
    if patch:
        # Restore ALL three extra links and solve the entire problem afresh.
        t = (K * T, Z)
        u = sub(add(unity, a), t)
        v = sub(u, c)
        y0 = sub(unity, scale(2, t))
        for v0, v1 in [
            ((u, y0), (add(u, t), unity)),
            ((add(u, t), y0), (add(u, scale(2, t)), unity)),
            ((zero, zero), (u, v)),
        ]:
            i = len(vertices)
            vertices.extend((v0, v1))
            links.append([i, i + 1])
    points = [(x, y, add(x, y), sub(x, y)) for x, y in vertices]
    nvar = len(links)
    rows = {}
    target = [(0, zero, unity), (1, zero, unity), (2, a, b), (2, c, d)]

    def row(j, q):
        return rows.setdefault((j, tag(q)), [zero] * (nvar + 1))

    for j, left, right in target:
        row(j, left)[-1] = one
        row(j, right)[-1] = neg(one)
    factors = []
    for col, (f, g) in enumerate(links):
        u0, u1 = points[f], points[g]
        delta = [sub(v, u) for u, v in zip(u0, u1)]
        factors.append(prod(delta))
        for k, (x, y) in enumerate(zip(u0, u1)):
            z = prod(delta[:k] + delta[k + 1 :])
            px, py = row(min(k, 2), x), row(min(k, 2), y)
            px[col] = add(px[col], z)
            py[col] = sub(py[col], z)
    return K, list(rows.values()), factors


def common(row):
    h = Z
    for a, b in row:
        if a != Z:
            h = h.gcd(a)
        if b != Z:
            h = h.gcd(b)
        if h == O:
            break
    return h


def simple(row):
    g = common(row.values())
    if g == O:
        return row
    return {j: divide(z, (g, Z)) for j, z in row.items()}


def detsolve(rows):
    """Sparse elimination over Q(t,h) with conjugation and content removal."""
    n = len(rows[0]) - 1
    A = [simple({i: z for i, z in enumerate(r) if z != zero}) for r in rows]
    picks = []

    def rule(i, x):
        s = (len(A[i]) - 1) * (counts[x] - 1)
        k = A[i][x]
        return s, degree(k), len(A[i]), i, x

    for col in range(n):
        counts = [0] * (n + 1)
        for row in A:
            for j in row:
                counts[j] += 1
        _, _, _, k, j = min(rule(u, v) for u, r in enumerate(A) for v in r if v != n)
        row = A.pop(k)
        pivot = row[j]
        if pivot[1] != Z:
            row = simple({v: mult(z, (pivot[0], -pivot[1])) for v, z in row.items()})
        pivot = row.pop(j)
        if pivot[1] != Z or pivot[0] == Z:
            raise ArithmeticError("pivot")
        picks.append((j, pivot[0], row))
        for i, B in enumerate(A):
            if j in B:
                m = B.pop(j)
                res = {v: scale(pivot[0], x) for v, x in B.items()}
                for v, x in row.items():
                    z = sub(res.get(v, zero), mult(x, m))
                    if z == zero:
                        res.pop(v, None)
                    else:
                        res[v] = z
                A[i] = simple(res) if res else {}
    if any(A):
        raise ArithmeticError("extra equations")
    b = O
    wy = {}
    for j, pivot, row in reversed(picks):
        z = scale(b, row.get(n, zero))
        z = sub(z, total(mult(h, wy[v]) for v, h in row.items() if v != n))
        c = common([z, (pivot, Z)])
        new = exact(pivot, c)
        wy = {v: scale(new, a) for v, a in wy.items()}
        wy[j] = divide(z, (c, Z))
        b = b * new
        # common content
        c = common([(b, Z)] + list(wy.values()))
        if c != O:
            b = exact(b, c)
            wy = {v: divide(a, (c, Z)) for v, a in wy.items()}
    return (b, Z), [wy[i] for i in range(n)]


def derive(rec):
    """Check exact polynomial identities and return a common denominator."""
    K, rows, factors = build(rec)
    D, Y = detsolve(rows)
    for r in rows:
        z = total(mult(x, y) for x, y in zip(r, Y) if x != zero)
        if z != mult(r[-1], D):
            raise ArithmeticError("row identity")
    masses = [mult(y, c) for y, c in zip(Y, factors)]
    denom = scale(K, D)
    if total(masses) != denom:
        raise ArithmeticError("total mass")
    if rec[3]:
        n = rec[2]
        u = (n * 6 * T * (1 - T) * (3 - 4 * T), n * (T - 1))
        if (
            masses[-1] != mult(D, u)
            or masses[-2] != scale(T, denom)
            or masses[-3] != scale(T, denom)
        ):
            raise ArithmeticError("corner")
    return D, Y, masses


def bernstein(p, l, r, n):
    # Coefficients, up to order reversal, of
    # [n(1+z)]^d p((l+r z)/(n(1+z))).
    d = p.degree()
    if d < 0:
        return []
    a = Poly([c * n ** (d - i) for i, c in enumerate(p.coeffs())])
    q = a(Poly([l, r - l]))
    z = Poly(list(reversed(q.coeffs())))(Poly([1, 1]))
    return z.coeffs()


def sign(p, l, r, n):
    if p == Z:
        return 0
    v = bernstein(p, l, r, n)
    if all(x >= 0 for x in v):
        return 1
    if all(x <= 0 for x in v):
        return -1
    return None


def decide(l, r, n, p, q, D, F, G, H, depth=0):
    # On the open subinterval certify (p+q*h)/D>0 away from
    # finitely many zeros. The proof takes limits at exceptional points.
    ds = sign(D, l, r, n)
    u = sign(p, l, r, n)
    v = sign(q, l, r, n)
    if ds and ((u == ds and v in [0, ds]) or (u == 0 and v == ds)):
        return 1
    if ds:
        j = sign(F, l, r, n)
        if (j == 1 and u == ds) or (j == -1 and v == ds):
            return 1
    if u and v == -u:
        # Use norm F=p^2-Wq^2 near a zero of D.
        y = sign(G, l, r, n)
        if y and sign(H, l, r, n) == u * y:
            return 1
    if depth >= 80:
        raise ArithmeticError(("undecided sign", l, r, n, ds, u, v))
    return decide(2 * l, l + r, 2 * n, p, q, D, F, G, H, depth + 1) + decide(
        l + r, 2 * r, 2 * n, p, q, D, F, G, H, depth + 1
    )


def verify_sign(x, den, l, r):
    g = common([x, (den, Z)])
    p, q = divide(x, (g, Z))
    D = exact(den, g)
    F = p * p - W * q * q
    c = D.gcd(F)
    # F/D=G/H
    G = exact(F, c)
    H = exact(D, c)
    return decide(l, r, 100000, p, q, D, F, G, H)


def audit(rec):
    D, Y, masses = derive(rec)
    n = rec[2]
    den = D[0] * n * U
    if D[1] != Z or den == Z:
        raise ArithmeticError("scalar")
    total = 0
    for x in masses[:-1] if rec[3] else masses:
        total += verify_sign(x, den, rec[0], rec[1])
    return total


def check(file):
    def R(k):
        n = 100000
        return 36 * k**3 - 48 * k * k * n + 16 * k * n**2 - n**3

    if not R(8097) < 0 < R(8098):
        raise ValueError("root bracket")
    start = 8097
    pieces = 0
    size = 0
    for i, line in enumerate(Path(file).read_text(encoding="ascii").splitlines(), 1):
        rec = json.loads(line)
        l, r, n, patch, vertices, links, _ = rec
        if not (
            start == l < r <= 50000
            and n > 0
            and patch in (0, 1)
            and (not patch or r <= 12000)
        ):
            raise ValueError("parameter interval")
        if not all(type(v) == int for v in (l, r, n, patch)):
            raise ValueError("integers required")
        if not all(
            len(v) == 5 and all(type(x) == int for x in v) for pt in vertices for v in pt
        ):
            raise ValueError("vertex coordinates")
        if not all(0 <= a < b < len(vertices) for a, b in links):
            raise ValueError("link indices")
        count = audit(rec)
        m = len(links) + 3 * patch
        size = max(size, m)
        pieces += count
        print("PASS", i, l, r, "/100000, segments", m, "sign tests", count, flush=True)
        start = r
    if start != 50000:
        raise ValueError("incomplete cover")
    print("PASS symbolic proof, at most", size, "segments,", pieces, "sign tests")


if __name__ == "__main__":
    check(Path(__file__).with_name("pairs.dat"))
