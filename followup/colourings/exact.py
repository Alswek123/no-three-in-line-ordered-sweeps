"""Exact arithmetic for the analytic profiles. Uses only the Python standard library."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, comb, prod
import sys

F = (Q(27, 14), Q(1), Q(-6), Q(4))
S = Q(2001, 2000)
C = Q(61, 100)
TARGET = Q(2001, 1400)
SKETCH = ('01201', '22010', '01022', '10122', '22101')


def value(coefficients, x):
    r = Q(0)
    for a in reversed(coefficients):
        r = r * x + a
    return r


def integral_poly(f):
    # Multiply f(x-t) by the average of f(x-rt) over 0<=r<=1,
    # then integrate 2 times that product over 0<=t<=x.
    out = [Q(0)] * (2 * len(f))
    for i, a in enumerate(f):
        for j, b in enumerate(f):
            for k in range(i + 1):
                for l in range(j + 1):
                    num = 2 * a * b * comb(i, k) * comb(j, l) * (-1)**(k+l)
                    out[i+j+1] += num / ((l+1)*(k+l+1))
    return out


def bernstein(column):
    # Expand the displayed Bernstein certificate back into the monomial basis.
    out = [Q()] * 8
    for i, v in enumerate(column):
        for j in range(8-i):
            out[i+j] += v * comb(7, i) * comb(7-i, j) * (-1)**j
    return out


def polynomials():
    J = integral_poly(F)
    assert J == [0, Q(729, 98), Q(135, 28), -Q(883, 42), Q(341, 84),
                 Q(139, 6), -Q(319, 15), Q(638, 105)]
    assert len(F) <= 4
    for x in (Q(0), Q(1, 3), Q(2, 3), Q(1)):
        assert S * (value(F, x) + value(F, 1-x)) == 2 * TARGET
    bound = Q(481, 147)
    print('J (ascending)', *J)
    arrays = [[0, 524880, 1106460, 1670568, 2150193, 2519540, 2781192, 2953272],
              [2953272, 3125352, 3207860, 3218919, 3192192, 3164044, 3160704, 3232320]]
    for side, col in enumerate(arrays):
        target = [987840 * sum(J[i] * comb(i,k) * side**(i-k) / 2**i
                               for i in range(k,8)) for k in range(8)]
        assert bernstein(col) == target and max(col) <= 987840 * bound
        assert bernstein([col[0]+1] + col[1:]) != target
        print('Bernstein', side, *col)
    z = sum(10**6 // k**2 for k in range(1,201))
    assert z * 61 >= 10**8
    print('truncated zeta (millionths)', z, 'times 61', z*61)
    peak = S*S*C*bound/2
    charge_integral = sum(a*b/(i+j+1) for i,a in enumerate(F) for j,b in enumerate(J))
    charge = S*S*C*Q(7,20)*charge_integral
    assert peak < Q(999,1000) and 12*S*S < 13
    assert charge_integral == Q(19603,6174)
    assert charge == Q(531990703087,784000000000)
    assert 1-charge > Q(8,25)
    assert 1/TARGET < Q(7,10) and C*Q(5,4)**2 == Q(61,64)
    print('risk coefficient bound', peak)
    print('colour ratio', 1/TARGET, 'integral fJ', charge_integral)
    print('charge', charge, 'count exponent limit from below', 1-charge)
    return J


def determinant(p, q, s):
    return (q[0]-p[0])*(s[1]-p[1]) - (q[1]-p[1])*(s[0]-p[0])


def sample(ok=True):
    colours = {(i,j): k for j, row in enumerate(SKETCH) for i,k in enumerate(row)}
    if not ok:
        for i in range(3):
            colours[i,0] = '0'
    triples = [p for p in combinations(colours,3) if not determinant(*p)]
    assert len(triples) == 152
    valid = all(len({colours[x] for x in p}) > 1 for p in triples)
    assert ok == valid
    if ok:
        print('5 by 5 example', *[list(colours.values()).count(i) for i in '012'],
              'collinear triples', len(triples))


def lattice(J):
    # Compare integer determinants to the reduced-gap formula for all pivots.
    count = 0
    allpairs = 0
    blocks = 0
    for n in range(1, 14):
        phi = [sum(gcd(d,t)==1 for t in range(1,d+1)) for d in range(n+1)]
        board = list(product(range(n), repeat=2))
        for X in range(n):
            x = Q(2*X+1, 2*n)
            f = [value(F, x-Q(a,n)) for a in range(X+1)]
            assert S*(f[0]+value(F, 1-x)) == 2*TARGET
            U = sum(f[a]*f[b]*Q(gcd(a,b), n*a)
                    for a in range(1,X+1) for b in range(1,a))
            by_d = Q(0)
            for d in range(1,n+1):
                u = Q(d,n)
                block = u*sum(f[d*j]*sum(f[d*k] for k in range(1,j))/j
                              for j in range(1,X//d+1))
                assert block <= value(J,x)/2 + 12*u
                by_d += Q(phi[d], d*d) * block
                blocks += 1
            assert U == by_d
            for Y in range(n):
                v = X,Y
                before = [p for p in board if p < v]
                seen = defaultdict(int)
                for i,j in combinations(before,2):
                    if not determinant(i,j,v):
                        seen[X-i[0], X-j[0]] += 1
                expected = {(0,0):comb(Y,2)} if Y>=2 else {}
                for a in range(1,X+1):
                    for b in range(1,a):
                        g = gcd(a,b)
                        expected[a,b] = 1 + Y*g//a + (n-1-Y)*g//a
                assert dict(seen) == expected
                R = S*S*sum(t*f[a]*f[b] for (a,b),t in seen.items()) / (n*n)
                assert R <= 8 + S*S*U
                count += 1
                allpairs += sum(seen.values())
    print('sizes 1 through 13: pivots', count, 'earlier incident pairs', allpairs,
          'divisor blocks', blocks)


def law(q):
    # A mixture of one shared uniform and four independent uniforms.
    # Every subset of a 2 by 2 board is legal. All computations are rational.
    assert all(0 <= x <= 1 for x in q)
    weights = {}
    for a in product((0,1), repeat=len(q)):
        weights[a] = Q(2,3)*prod(p if t else 1-p for t,p in zip(a,q))
    breaks = sorted(set(q) | {0,1})
    for lo,hi in zip(breaks,breaks[1:]):
        a = tuple(int(x>=hi) for x in q)
        weights[a] += (hi-lo)*Q(1,3)
    assert sum(weights.values()) == 1
    return {a:p for a,p in weights.items() if p}


def multiround():
    x = [tuple(Q(t,16) for t in row) for row in
         [(1,4,2,5), (6,3,6,1), (5,5,4,6)]]
    law_Z = {(1,1,1,1):Q(1)}
    D = [Q(1)]*4
    states = changes = positive = 0
    for plan in x:
        after = [d-u for d,u in zip(D,plan)]
        assert min(after) >= Q(1,4)
        next_Z = defaultdict(Q)
        for z,k in law_Z.items():
            states += 1
            Y = [v/d for v,d in zip(z,D)]
            q = [u*v for u,v in zip(plan,Y)]
            outcomes = law(q)
            for i in range(4):
                assert sum(p*a[i] for a,p in outcomes.items()) == q[i]
            moved = {}
            for a,p in outcomes.items():
                changes += 1
                nextState = tuple(v-t for v,t in zip(z,a))
                assert min(nextState)>=0
                next_Z[nextState] += p*k
                moved[a] = [v/d for v,d in zip(nextState,after)]
                for i in range(4):
                    assert moved[a][i] - Y[i] == (q[i]-a[i])/after[i]
            for i,j in combinations(range(4),2):
                cov = sum(p*a[i]*a[j] for a,p in outcomes.items()) - q[i]*q[j]
                drift = sum(p*moved[a][i]*moved[a][j] for a,p in outcomes.items()) - Y[i]*Y[j]
                assert drift == cov/(after[i]*after[j])
                positive += int(drift>0)
        D,law_Z = after, next_Z
        assert sum(law_Z.values()) == 1
        for i in range(4):
            assert sum(p*z[i]/D[i] for z,p in law_Z.items()) == 1
    assert positive > 0 and D == [Q(1,4)]*4
    print('correlated test: states', states, 'transitions', changes,
          'positive pair drifts', positive)


def reserve():
    edges = [(0,1,2),(0,3,4)]
    lists = [(0,1,2,3),(0,1,2,4),(1,2,3,4),(0,2,3,5),(1,2,3,5)]
    counts = {}
    for mask in range(32):
        sites = [i for i in range(5) if mask >> i & 1]
        count = 0
        for f in product(*(lists[i] for i in sites)):
            assignment = dict(zip(sites,f))
            if all(any(i not in assignment for i in e) or
                   len({assignment[i] for i in e})>1 for e in edges):
                count += 1
        counts[mask] = count
    tests = 0
    for mask in range(32):
        for j in range(5):
            if not (mask >> j & 1):
                assert counts[mask | (1<<j)] >= 2*counts[mask]
                tests += 1
    print('reserve test: induced subsets', len(counts), 'growth tests', tests,
          'full solutions', counts[31])


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Rerun without -O to enable all assertions')
    J = polynomials()
    sample()
    sample(False)
    lattice(J)
    multiround()
    reserve()
    print('PASS exact checks')
