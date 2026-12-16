"""Construct exact masses at a rational parameter. Run 'python example.py 1/4'.

Only the standard library is needed. This check solves the full formal jump
system and tests the resulting densities on the actual projected intervals.
The continuous-parameter proof is in bands.py.
"""
import sys
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import total_ordering
from math import isqrt
from pathlib import Path
import bands


@total_ordering
class Quad:
    """p + q sqrt(r) for one fixed nonsquare r, or just p if r is square."""
    rad = F(0)

    def __init__(self, p, q=0):
        self.p = F(p)
        self.q = F(q)

    def __neg__(self):
        return Quad(-self.p, -self.q)

    def __add__(self, other):
        return Quad(self.p+other.p, self.q+other.q)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Quad(self.p*other.p+self.rad*self.q*other.q, self.p*other.q+self.q*other.p)

    def __truediv__(self, other):
        y = self*Quad(other.p,-other.q)
        d = other.p**2-self.rad*other.q**2
        return Quad(y.p/d,y.q/d)

    def __eq__(self, other):
        return self.p == other.p and self.q == other.q

    def __lt__(self, other):
        d = self-other
        if d.q == 0:
            return d.p < 0
        if d.q < 0:
            return d.p <= 0 or d.p**2 < self.rad*d.q**2
        return d.p < 0 and d.p**2 > self.rad*d.q**2

    def decimal(self):
        def dec(f):
            return Decimal(f.numerator)/Decimal(f.denominator)
        with localcontext() as ctx:
            ctx.prec = 50
            return format(dec(self.p)+dec(self.q)*dec(self.rad).sqrt(), '.12f')

    def __str__(self):
        return f'({self.p}) + ({self.q})*sqrt({self.rad})'


zero, one = Quad(0), Quad(1)


def root(r):
    a, b = isqrt(r.numerator), isqrt(r.denominator)
    if F(a*a, b*b) == r:
        Quad.rad = F(0)
        return Quad(F(a,b))
    Quad.rad = r
    return Quad(0,1)


def weights(labels, values, edges, n):
    # Work with all rows. Treat different formal labels separately even
    # if their concrete values happen to agree for this parameter.
    tags = [(0,)*5] + [tuple(n*int(k==i) for k in range(5)) for i in range(5)]
    z,u,a,b,c,d = tags
    target = {(j,x): Quad((-1)**k) for j,group in enumerate([(z,u),(z,u),(a,b,c,d)])
              for k,x in enumerate(group)}
    keys = {(min(k,2),x) for pt in labels for k,x in enumerate(pt)} | set(target)
    m = len(edges)
    rows = {k:[zero]*m + [target.get(k,zero)] for k in sorted(keys)}
    for s,(i,j) in enumerate(edges):
        for k in range(4):
            density = one/(values[j][k]-values[i][k])
            rows[min(k,2),labels[i][k]][s] += density
            rows[min(k,2),labels[j][k]][s] -= density
    A = list(rows.values())
    # Forward elimination, then back-substitution.
    for i in range(m):
        j = next(k for k in range(i,len(A)) if A[k][i] != zero)
        A[i], A[j] = A[j], A[i]
        for h in range(i+1,len(A)):
            if A[h][i] == zero:
                continue
            r = A[h][i]/A[i][i]
            for k in range(i,m+1):
                if A[i][k] != zero:
                    A[h][k] -= r*A[i][k]
    x = [zero]*m
    for i in reversed(range(m)):
        x[i] = (A[i][-1]-sum((A[i][k]*x[k] for k in range(i+1,m)),zero))/A[i][i]
    bands.require(min(x)>zero and sum(x,zero)==one,'mass or sign')
    bands.require(all(r[-1]==zero for r in A[m:]),'inconsistent extra row')
    return x


def intervals(v, edges, x, endpoints):
    a,b,c,d = endpoints
    total = 0
    for forms, goals in zip([(0,), (1,), (2,3)],
                             [[(zero,one)],[(zero,one)],[(a,b),(c,d)]]):
        spans = []
        cuts = [z for i in goals for z in i]
        for (i,j),m in zip(edges,x):
            for k in forms:
                l,h = sorted((v[i][k],v[j][k]))
                spans.append((l,h,m/(h-l)))
                cuts.extend((l,h))
        cuts.sort()
        for lo,hi in zip(cuts,cuts[1:]):
            if lo == hi:
                continue
            w = sum((r for l,h,r in spans if l<=lo and hi<=h),zero)
            target = Quad(sum(l<=lo and hi<=h for l,h in goals))
            bands.require(w==target,'density on a knot interval')
            total += 1
    return total


def run(t, exact=False, verbose=True):
    s = 1-t
    if not 0<t<1 or 36*t*t-8*t-1>0 or 12*t*t-16*t+3>0:
        raise ValueError('Choose t in [(4-sqrt(7))/6, (2+sqrt(13))/18].')
    delta = root(1+1/(12*t*s))
    u,v = Quad(F(1,2))-Quad(s)*delta, Quad(F(1,2))+Quad(t)*delta
    endpoints = (u-Quad(t),u+Quad(t),v-Quad(s),v+Quad(s))
    data = Path(__file__).with_name('bands.dat').read_text(encoding='ascii')
    for i,block in enumerate(data.strip().split('\n\n'),1):
        l,h,n,labels,edges = bands.read(block)
        if l<=100000*t<=h:
            break
    else:
        raise ValueError('missing list')

    def at(tup):
        return sum((Quad(F(k,n))*z for k,z in zip(tup,(one,*endpoints))),zero)
    points = [[at(y) for y in pt] for pt in labels]
    x = weights(labels,points,edges,n)
    spans = intervals(points,edges,x,endpoints)
    print('PASS t',t,'list',i,'segments',len(x),'verified intervals',spans)
    if not verbose:
        return
    fmt = str if exact else Quad.decimal
    print('A B C D',*[fmt(k) for k in endpoints])
    print('Vertices (T, V)')
    for i,v in enumerate(points):
        print(chr(65+i), fmt(v[0]),fmt(v[1]))
    print('Uniform segment masses')
    for (i,j),m in zip(edges,x):
        print(chr(65+i)+chr(65+j),fmt(m))


if __name__=='__main__':
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('t', type=F, nargs='?', default=F(1,4))
    p.add_argument('--exact', action='store_true', help='Print exact field elements')
    args = p.parse_args()
    try:
        run(args.t,args.exact)
    except ValueError as e:
        sys.exit(str(e))
