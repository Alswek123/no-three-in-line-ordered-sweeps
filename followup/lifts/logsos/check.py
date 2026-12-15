"""Finite exact tests of identities used in the logarithmic-degree draft.

Run with python -B -S check.py. These tests do not verify asymptotic estimates.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd


# A four-site high line, several anchored pairs, and crossing low lines.
V = [(4, 4), (0, 2), (2, 3), (6, 5), (3, 2), (5, 6), (2, 5),
     (6, 3), (3, 6), (5, 2), (4, 2), (4, 6), (6, 1)]
N = len(V)
FULL = (1 << N) - 1
BITS = [1 << i for i in range(N)]
ALL = range(FULL + 1)
D = 4


def require(b):
    if not b:
        raise ArithmeticError("finite identity failed")


def sub(mask):
    t = mask
    while True:
        yield t
        if not t:
            return
        t = (t-1) & mask


def transform(a, sign=1):
    b = list(a)
    for bit in BITS:
        for s in ALL:
            if s & bit:
                b[s] += sign*b[s ^ bit]
    return b


def lines():
    result = {}
    for (x, y), (u, v) in combinations(V, 2):
        dx, dy = u-x, v-y
        h = max(abs(dx), abs(dy)) // gcd(dx, dy)
        mask = sum(b for b, (i, j) in zip(BITS, V)
                   if dx*(j-y) == dy*(i-x))
        if mask.bit_count() >= 3:
            result[mask] = h
    return result


LINES = lines()
LO = [e for e in LINES if LINES[e] <= 1]
HI = [e for e in LINES if LINES[e] > 1]
LEGAL = [all((s & e).bit_count() <= 2 for e in LINES) for s in ALL]
BAD = [int(any((s & e).bit_count() > 2 for e in HI)) for s in ALL]
MU = transform(BAD, -1)
C = [((37*s + 11*s*s + 3) % 43 - 21)
     if LEGAL[s] and s.bit_count() <= D else 0 for s in ALL]
VAL = transform(C)


def delta(y, a):
    # Only called when a is contained in y.
    return sum((-1)**t.bit_count()*VAL[y ^ t] for t in sub(a))


def inversion():
    # Direct product in the Boolean ring, compared to exact intersections.
    terms = [(s, c) for s, c in enumerate(C) if c]
    direct = [0]*(FULL+1)
    for (i, u), (j, v) in product(terms, repeat=2):
        direct[i | j] += BAD[i | j]*u*v
    target = transform(direct)
    calc = [0]*(FULL+1)
    count = 0
    types = set()
    mult = set()
    for f, coeff in enumerate(MU):
        if not coeff:
            continue
        conflicts = [e & f for e in HI if (e & f).bit_count() >= 3]
        require(all(any(e & b for e in conflicts) for b in BITS if f & b))
        parts = [a for a in sub(f) if LEGAL[a] and a.bit_count() <= D]
        rows = [(a, b) for a, b in product(parts, repeat=2) if a | b == f]
        for a, b in rows:
            q, r, shared = a & ~b, b & ~a, a & b
            require(q and r)
            for e in conflicts:
                t = tuple((s & e).bit_count() for s in (q, r, shared))
                require(t in {(1, 2, 0), (2, 1, 0), (1, 1, 1), (2, 2, 0)})
                types.add(t)
            mult.add(any(sum(bool(p & e) for e in conflicts) > 1
                         for p in BITS if p & r))
        count += len(rows)
        if not rows:
            continue
        for h in sub(FULL ^ f):
            exact = {a: delta(h | a, a) for a in parts}
            calc[h | f] += coeff*sum(exact[a]*exact[b] for a, b in rows)
    require(target == calc and len(types) == 4 and mult == {False, True})
    print("PASS Boolean defect and exact intersections", len(terms), count, len(ALL))


def at_one():
    # Rooted inclusion-exclusion using pairs on distinct high lines.
    for i in BITS:
        direct = transform([c if BAD[j | i] else 0 for j, c in enumerate(C)])
        choices = [[0] + [a | b for a, b in combinations(
            [p for p in BITS if p & e and p != i], 2)] for e in HI if i & e]
        calc = [0]*(FULL+1)
        for u in product(*choices):
            a = sum(u)
            if not a or a.bit_count() > D:
                continue
            for h in sub(FULL ^ a):
                calc[a | h] += (-1)**(a.bit_count()//2+1)*delta(a | h, a)
        require(calc == direct)
    print("PASS rooted deletion", len(BITS)*len(ALL))


def thin():
    # Polynomial signs and a different rational retention at different sites.
    # The common expectation denominator after this transform is 5**N.
    def average(a):
        b = list(a)
        for i, bit in enumerate(BITS):
            r = i % 4 + 1
            for s in ALL:
                if not s & bit:
                    b[s | bit] = (5-r)*b[s] + r*b[s | bit]
                    b[s] *= 5
        return b

    norm = average([v*v for v in VAL])
    for k in range(1, D+1):
        vals = [0]*(FULL+1)
        for a in map(sum, combinations(BITS, k)):
            for h in sub(FULL ^ a):
                vals[h | a] += delta(h | a, a)**2
        require(all(u <= comb(D, k)*5**k*v
                    for u, v in zip(average(vals), norm)))
    print("PASS thinning inequality on all initial supports", D*len(ALL))


def sweep():
    # A toy order with two line rules. Long means height two here.
    # Only a finite identity is being checked, with no asymptotic parameters.
    lns = [s for s in LINES if LINES[s] <= 2]
    n = 10
    v = BITS[:n]
    pencil = {i: [e for e in lns if e & i] for i in v}
    m = {i: Q(4+j % 3, 100) for j, i in enumerate(v)}
    cap = Q(101, 100)
    delta0 = Q(1, 4)

    def factor(e, pre, s):
        hits = e & s
        if hits.bit_count() >= 2:
            return Q(0), Q(0), 0
        if LINES[e] == 1:
            k = 2 - hits.bit_count()
            b = 2 - sum(m[j] for j in v if j & pre & e)
            return k/b if b != 2 else Q(k, 2), Q(1, k), b
        if not hits:
            return Q(1), Q(0), 0
        b = Q(1) - sum(m[j] for j in v if j & pre & e and j > hits)
        return 1/b, Q(1), b

    def times(a):
        p = Q(1)
        for t in a:
            p *= t
        return p

    flags = set()
    paths = 0
    prob = {0: Q(1)}
    mart = {0: {e: Q(1) for e in lns}}
    for i in v:
        for omit in [0] + pencil[i]:
            require(sum(prob[s]*times(mart[s][e] for e in pencil[i] if e != omit)
                        for s in prob) == 1)
        np, nz = {}, {}
        for s, w in prob.items():
            fs = {e: factor(e, i-1, s) for e in pencil[i]}
            prod = times(t[0] for t in fs.values())
            t = m[i]*min(prod, cap)
            flags.add((prod == 0, prod > cap))
            for e, (x, a, b) in fs.items():
                if x:
                    other = times(fs[g][0] for g in fs if g != e)
                    require(m[i]*min(other, delta0*cap) <= t/x <=
                            m[i]*min(other, 2*cap))
            for bit, chance in [(0, 1-t), (1, t)]:
                if not chance:
                    continue
                sp = s | bit*i
                np[sp], nz[sp] = w*chance, dict(mart[s])
                for e, (x, a, b) in fs.items():
                    mult = (1-a*bit)/(1-a*t)
                    nz[sp][e] *= mult
                    xp = factor(e, 2*i-1, sp)[0]
                    ratio = (1-t/x/b)/(1-m[i]/b) if a else Q(1)
                    require(xp == x*mult*ratio)
                    paths += 1
        prob, mart = np, nz
        require(sum(prob.values()) == 1)
    require(len(flags) == 3)
    for r in range(1 << n):
        if r.bit_count() > 2:
            continue
        left = sum(w*VAL[s ^ r] for s, w in prob.items() if s & r == r)
        right = sum(w*(prob.get(s | r, 0)/w)*VAL[s]
                    for s, w in prob.items() if not s & r)
        require(left == right)
    print("PASS rational trial paths and insertion", paths, len(prob))


if __name__ == "__main__":
    require(len(LO) >= 2 and len(HI) >= 5)
    sweep()
    inversion()
    at_one()
    thin()
