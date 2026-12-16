"""An exact small-dimensional solver for the eventual checkerboard formula.

Pure Python 3.10+. The small convex program is solved exactly for the input
when the certificates pass. Equality to the board optimum is a theorem for
all sufficiently large n. This file alone does not certify a cutoff.
"""
from fractions import Fraction as Q
from itertools import pairwise
from math import lcm
from functools import lru_cache


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def dot(x, y):
    return sum(a*b for a,b in zip(x, y, strict=True))


class Vec(tuple):
    def __add__(self, v):
        return Vec(x+y for x,y in zip(self,v,strict=True))

    def __sub__(self, v):
        return Vec(x-y for x,y in zip(self,v,strict=True))

    def __neg__(self):
        return Vec(-x for x in self)

    def __mul__(self, k):
        return Vec(k*x for x in self)

    __rmul__ = __mul__


def unit(d, i):
    return Vec(int(i == j) for j in range(d))


class Hinge:
    """Dual of the minimum of base(x)+sum cap_i max(0, F_i(x)).
    Solve max sum c_i z_i subject to A z = b, 0 <= z_i <= cap_i.
    The columns of A are the linear parts, c the constant parts of F.
    A bounded-variable simplex proposes a solution. Both sides are
    checked by the caller, without any tolerance.
    """
    def __init__(self, base, nodes):
        self.n = len(nodes)
        self.r = len(base)-1
        self.b = Vec(-x for x in base[1:])
        sg = [1 if x >= 0 else -1 for x in self.b]
        self.A = [Vec(z[1:]) for z,cap in nodes]
        self.c = [z[0] for z,cap in nodes]
        self.cap = [cap for z,cap in nodes]+[None]*self.r
        self.A.extend(s*unit(self.r,i) for i,s in enumerate(sg))
        self.basis = list(range(self.n,self.n+self.r))
        self.at_upper = set()
        # Rows of the inverse of the current basis, initially diagonal.
        self.W = [Vec(map(Q,v)) for v in self.A[self.n:]]
        self.v = Vec(map(lambda x: Q(abs(x)), self.b))
        self.steps = 0

    def replace(self, row, j, h, new_value):
        old = self.basis[row]
        rev = self.W[row]*(1/h[row])
        self.W = [w-rev*x for x,w in zip(h,self.W)]
        self.W[row] = rev
        self.basis[row] = j
        self.v = Vec(new_value if i == row else x for i,x in enumerate(self.v))
        self.at_upper.discard(j)
        return old

    def optimize(self, cost):
        # Smallest-index entering variable and tie breaking.
        seen = set()
        while True:
            key = (tuple(self.basis),tuple(sorted(self.at_upper)))
            require(key not in seen,'a repeated simplex basis')
            seen.add(key)
            self.steps += 1
            zero = Vec(Q(0) for _ in range(self.r))
            y = sum((w*cost[j] for w,j in zip(self.W,self.basis) if cost[j]),zero)
            for j,c in enumerate(cost):
                if j in self.basis:
                    continue
                sign = -1 if j in self.at_upper else 1
                if sign*(c-dot(y,self.A[j])) > 0:
                    break
            else:
                return -y
            h = Vec(dot(w,self.A[j]) for w in self.W)
            choices = []
            if self.cap[j] is not None:
                choices.append((Q(self.cap[j]), j, None))
            for i, k in enumerate(self.basis):
                d = sign*h[i]
                if d > 0:
                    choices.append((self.v[i]/d, k, i))
                if d < 0 and self.cap[k] is not None:
                    choices.append(((self.v[i]-self.cap[k])/d, k, i))
            require(choices,'no finite simplex step')
            step, k, row = min(choices)
            require(step >= 0,'negative step')
            self.v -= h*(sign*step)
            if row is None:
                self.at_upper.symmetric_difference_update([j])
                continue
            if self.v[row] != 0:
                require(self.v[row] == self.cap[k], 'bad upper bound')
                self.at_upper.add(k)
            self.replace(row, j, h, step if sign == 1 else self.cap[j]-step)

    def solve(self):
        self.optimize([0]*self.n+[-1]*self.r)
        for i,k in enumerate(self.basis):
            if k >= self.n:
                require(self.v[i] == 0, 'need more candidate hinges')
                j = next((j for j in range(self.n) if j not in self.basis
                          and dot(self.W[i],self.A[j]) != 0),None)
                require(j is not None, 'rank-deficient hinge set')
                h = Vec(dot(w,self.A[j]) for w in self.W)
                self.replace(i,j,h,Q(self.cap[j] if j in self.at_upper else 0))
        x = self.optimize(self.c)
        z = [Q(k if j in self.at_upper else 0) for j,k in enumerate(self.cap[:self.n])]
        for j,v in zip(self.basis,self.v):
            z[j] = v
        return (Q(1),*x),z


def breaks(n):
    # These integers only propose short windows. The final verifier does
    # not use a tolerance or depend on the quality of the proposed cuts.
    den = 1 << (n.bit_length()+48)
    l,h = 4*den,5*den
    while h-l > 1:
        w = (h+l)//2
        if w**3-24*w*den**2+14*den**3 < 0:
            l = w
        else:
            h = w
    b = (Q(l,den)-4)/6
    a = 2*b*b+3*b+Q(1,3)
    m = 1/(a+4*b+2)
    h = 2*b*m
    L = 1-a*m
    return tuple(int(n*x) for x in (m,L-m,L,L-(2+2*b-a)*m,L-h/2,L+h/2))


def size(n,e):
    return 6+e if n%2 else 8


@lru_cache(maxsize=128)
def table(p, form, sign):
    one,k,l,a,mu,d1,u1 = (unit(p+1,i) for i in range(7))
    z = one*0
    d2,u2 = (unit(p+1,7),unit(p+1,8)) if p == 8 else (d1,u1)
    v = sign*unit(p+1,7) if p == 7 else z
    # A label stores the three coefficient rows of the quadratic in j.
    if form < 2:
        d,other,u = (d1,d2,u1) if not form else (d2,d1,u2)
        return {'z':(z,z,z), 'i':(d,z,-2*k),
                'o':(one-2*a-other,-2*l,-2*k), 'm':(u,mu,z)}
    return {'z':(z,z,z), 'h':(one-u1-u2,-mu,z), 'q':(a+v,l,k)}


def allowed(n,k,j):
    if k < 2:
        return 'ziom' if 3*n <= 10*j <= 5*n else 'zio'
    return 'zhq' if 5*j >= n else 'zh'


def blocks(n,e,w):
    # Collect levels in arithmetic progressions with the same branch.
    # A singleton inside a short window can be a hinge of two branches.
    m,M,L,G,F,E = breaks(n)
    for k in range(3):
        bounds = {0,1,n}
        if k < 2:
            shifts = [(e+(1-k)*(n-1))%2]
            knots = m,M,L
            bounds.update([(3*n+9)//10,n//2+1])
        else:
            shifts = [(n-1)%2]
            if size(n,e) == 7:
                shifts.append(shifts[0]+2)
            knots = G,F,E
            bounds.add((n+4)//5)
        dy = 2*len(shifts)
        for v in knots:
            bounds.update(j for j in range(v-w,v+w+3) if 0 < j < n)
        for lo,hi in pairwise(sorted(bounds)):
            for r in shifts:
                j = lo+(r-lo)%dy
                if j >= hi:
                    continue
                count = 1+(hi-1-j)//dy
                sign = 1-2*((n-1+j)//2 % 2) if k == 2 else 1
                wt = (2 if j else 1)*(2 if k == 2 else 1)
                if k < 2:
                    base = 'i' if j <= m else ('m' if j <= M else ('o' if j <= L else 'z'))
                    pair = [('i','m'),('m','o'),('o','z')]
                else:
                    base = 'z' if j <= G else ('h' if F < j <= E else 'q')
                    pair = [('z','q'),('q','h'),('h','q')]
                options = allowed(n,k,j)
                require(options == allowed(n,k,j+(count-1)*dy),'bad range')
                choices = [base]
                for v in sorted(range(3),key=lambda i:abs(2*j-2*knots[i]-1)):
                    x,y = pair[v]
                    if knots[v]-w <= j <= knots[v]+w+1 and x in options and y in options:
                        choices = [x,y]
                        break
                require(all(u in options for u in choices),'unavailable branch')
                if len(choices)>1:
                    require(count == 1,'a hinge must be a single node')
                yield k,sign,j,dy,count,wt,choices


def vecsum(poly,j,dy,count):
    t = count*(count-1)//2
    t2 = count*(count-1)*(2*count-1)//6
    return (poly[0]*count + poly[1]*(count*j+dy*t)
            + poly[2]*(count*j*j+2*dy*j*t+dy*dy*t2))


def minimum(poly,x,j,dy,count):
    c,b,a = (dot(v,x) for v in poly)
    steps = [0, count-1]
    if a > 0:
        t = (-b-2*a*j)//(2*a*dy)
        steps += [u for u in (t,t+1) if 0 <= u < count]
    return min(c+b*v+a*v*v for v in (j+u*dy for u in steps))


def plan(n,e,w):
    p = size(n,e)
    base = unit(p+1,-1)
    nodes, parts = [], []
    for k,s,j,dy,c,wt,pick in blocks(n,e,w):
        tb = table(p,k,s)
        vals = [vecsum(tb[v],j,dy,c) for v in pick]
        base += wt*vals[0]
        if len(pick)>1:
            nodes.append((vals[1]-vals[0],wt))
        parts.append((j,dy,c,wt,[tb[v] for v in pick],
                      [tb[v] for v in allowed(n,k,j)]))
    return base,nodes,parts


def certify(n, e, x, z, w):
    # The lower problem retains at most two branches per node. Its dual
    # certificate (z) and a matching full value at x prove the exact minimum.
    base,nodes,parts = plan(n,e,w)
    require(x[0] == 1 and len(z) == len(nodes),'certificate dimensions')
    den = lcm(*(v.denominator for v in x))
    X = tuple(int(v*den) for v in x)
    d = lcm(*(v.denominator for v in z))
    low = base*d
    for (v,c),h in zip(nodes,z,strict=True):
        require(0 <= h <= c, 'dual range')
        low += int(h*d)*v
    require(not any(low[1:]), 'dual slope')
    cost = 0
    for j,dy,count,wt,candidates,allpoly in parts:
        active = max(candidates,key=lambda g:dot(vecsum(g,j,dy,count),X))
        for g in allpoly:
            diff = tuple(a-b for a,b in zip(active,g))
            require(minimum(diff,X,j,dy,count) >= 0,'a missing alternative')
        cost += wt*dot(vecsum(active,j,dy,count),X)
    require(cost*d == low[0]*den,'unequal bounds')
    return Q(2*cost,den)


def solve(n, e, w=3):
    require(n >= 8 and e in (0,1) and w >= 1, 'input range')
    base,nodes,_ = plan(n,e,w)
    problem = Hinge(base,nodes)
    x,z = problem.solve()
    return certify(n,e,x,z,w),x,z,problem.steps


def answer(n,e):
    for width in (3,4,6,9,13,22,34,55):
        try:
            return solve(n,e,width)
        except ArithmeticError as exc:
            last = exc
    raise ArithmeticError('no certificate within these windows') from last


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('e',type=int,choices=(0,1))
    parser.add_argument('--parameters',action='store_true')
    opts = parser.parse_args()
    N,E = opts.n,opts.e
    value,x,z,pivots = answer(N,E)
    print('Side',N,'colour',E,'parameters',size(N,E))
    print('Certified minimum of the reduced formula',value)
    print('Board equality is eventual. No explicit general cutoff is claimed.')
    if opts.parameters:
        print('Coefficients for the integer argument j, in the order of table()')
        print(' '.join(map(str,x[1:])))
