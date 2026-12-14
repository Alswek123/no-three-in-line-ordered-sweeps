"""A two-coordinate periodic correction. Check prices and circle arithmetic exactly.

All cells are closed. Signed vertical displacements reduce modulo 2*a.
The four-variable subadditivity proof reduces to merging two admissible
moves as explained in parity-cut.md. No numerical solver is used.
"""
from itertools import product
from periodic import (a, b, j, T, K, Z, ONE, vL, P, Q, h, alpha, gamma, delta,
                      linear_A, linear_B, Aknots, Bknots, value, require,
                      vertices, interval, audit, floor_field, phi)
from periodic_count import level_sum

c = Aknots[2]
f = Bknots[2]
weight = vL-delta
CP = [(Z, Z, Z), (Z, Z, Z), (Z, ONE, -c), (Z, Z, 2*h)]
CQ = [(Z, Z, h), (Z, -ONE, f), (Z, Z, Z), (Z, Z, Z)]
error = K(4)/3+8*a


def piece(t, y, high):
    base = j*t-(t*t+y*y)/2
    return base + ((a+t)*(y-t) if high else Z)


def Phi(x, y):
    m = floor_field(x/delta)
    t = x-m*delta
    v = y-m*a
    v -= 2*a*floor_field((v+a)/(2*a))
    y = max(v, -v)
    require(0 <= t < delta and 0 <= y <= a, "reduction")
    return piece(t, y, y > t)


def strip(f, lo, hi):
    k = f(Z, Z)
    u, v = f(ONE, Z)-k, f(Z, ONE)-k
    return interval(u, v, k, lo, hi)


def cells(walls, cost, r, v, tag):
    pts = vertices(walls)
    if not pts:
        return 0
    low = [floor_field(r(x, y)/delta) for x, y in pts]
    count = 0
    for m in range(min(low)-1, max(low)+1):
        def t(x, y):
            return r(x, y)-m*delta
        H = walls+strip(t, Z, delta)
        here = vertices(H)
        if not here:
            continue
        vert = [floor_field((v(x, y)-m*a)/a) for x, y in here]
        for k in range(min(vert)-1, max(vert)+1):
            def lam(x, y):
                z = v(x, y)-(m+k)*a
                return z if k%2 == 0 else a-z
            D = H+strip(lam, Z, a)
            for upper in (False, True):
                def F(x, y):
                    return cost(x, y)-piece(t(x, y), lam(x, y), upper)
                def step(x, y):
                    return lam(x, y)-t(x, y)
                L = strip(step, Z, a) if upper else strip(step, -delta, Z)
                count += audit(F, D+L, (tag, m, k, upper))
    require(count, ("empty partition", tag))
    return count


def site(idx):
    walls = [(ONE, -ONE, Z), (Z, ONE, ONE), (-ONE, -ONE, -ONE)]
    args = ((ONE, Z, Z), (Z, ONE, Z), (ONE, ONE, -ONE), (ONE, -ONE, ONE))
    for (u, v, k), cuts, i in zip(args, (Aknots, Aknots, Bknots, Bknots), idx):
        walls += interval(u, v, k, cuts[i], cuts[i+1])

    def total(A, B, x, z):
        i, l, s, t = idx
        return (value(A[i], x)+value(A[l], z)
                + value(B[s], x+z-1)+value(B[t], 1+x-z))

    return cells(walls, lambda x, z: T*(total(P, Q, x, z)-1),
                 lambda x, z: weight-total(linear_A, linear_B, x, z),
                 lambda x, z: total(CP, CQ, x, z)-2*h, idx)


def holes():
    count = 0
    for S, deriv, V, cuts in ((P, linear_A, CP, Aknots), (Q, linear_B, CQ, Bknots)):
        for i in range(4):
            walls = interval(ONE, Z, Z, cuts[i], cuts[i+1])+interval(Z, ONE, Z, Z, Z)
            count += cells(walls, lambda x, _: T*value(S[i], x),
                           lambda x, _: -value(deriv[i], x),
                           lambda x, _: value(V[i], x), ("hole", i))
    return count


def identities():
    require(delta > 4*a > 0 and j > 2*a and b > 2*a, "slopes")
    require(T-b*weight > K(66)/100 and error/(T-b*weight) < K(238)/100, "inverse")
    require(gamma == alpha-4*h and 2*a == h and j+b == delta and j*j-b*b == a*a, "parameters")
    from quadrature import inspect
    require(inspect(CP, Aknots)+inspect(CQ, Bknots) == h, "vertical integral")
    mean = (j*delta*delta-delta*delta*delta/3-a*a*delta/2+2*a*a*a/3)/(2*delta*T)
    old = (j*delta*delta/2-delta*delta*delta/6-a*a*delta/2+a*a*a/3)/(delta*T)
    peak = j*j/(2*T)
    require(mean == old+a*a/(4*T), "increase")
    for tag, t in (("mean", mean), ("peak", peak)):
        n = floor_field(t*10**15)
        require(n < t*10**15 < n+1, tag)
        print("PASS", tag, "between", n, "and", n+1, "in units 10^-15")


def census(N):
    den = 10**24
    lo = floor_field(den*alpha)
    require(N < den//10 and j*j/2 < T/250, "filter")
    counts = [0]*4
    first = []
    for n in range(1, N+1):
        t = n*lo%den
        if 250*t > den and t+n < den:
            continue
        k = floor_field(n*alpha)
        D = n*alpha-k
        cut = Phi(-4*n*h*delta-weight*D, Z) > T*D+error/n
        prior = phi(n*gamma*delta-vL*D) > T*D+K(4)/(3*n)
        counts[2*int(cut)+int(prior)] += 1
        if cut and not prior and len(first) < 5:
            first.append((n, k))
    print("PASS through", N, "new", counts[2]+counts[3], "old", counts[1]+counts[3],
          "union", sum(counts[1:]))
    print("First five additional (side, excluded count)", first)


def exact(n, e):
    rows = [level_sum(n, 1-n, Bknots, Q, linear_B)]*2
    extra = [level_sum(n, 1-n, Bknots, Q, CQ)[1]]*2
    for i in (e, e+1-n):
        rows.append(level_sum(n, i, Aknots, P, linear_A))
        extra.append(level_sum(n, i, Aknots, P, CP)[1])
    B, deriv = (2*sum(row) for row in zip(*rows))
    k = floor_field(n*alpha)
    margin = k*T+Phi(k*weight-deriv, 2*sum(extra)-2*h*k)-B
    print("Exact cut", n, e, "K", k, "margin * 1e9 floored", floor_field(margin*10**9))
    return margin


if __name__ == "__main__":
    identities()
    print("PASS unused capacity cells", holes())
    counts = [site(i) for i in product(range(4), repeat=4)]
    require(sum(bool(t) for t in counts) == 31, "domain cells")
    print("PASS 31 nonempty basic cells, phase subdivisions", sum(counts))
    census(10**6)
    for e in (0, 1):
        require(exact(2675, e) > 0, "2675")
