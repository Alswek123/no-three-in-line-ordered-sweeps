"""Exact subdivision and extrema for the three functions from waves.py."""
from functools import lru_cache
from itertools import pairwise
from waves import (K, HALF, TWO, c, dec, fl, lm, lf, phase, require, signed, value,
                   weights)


Z = K()
U = K(1)
# Linear parts of the phases, multiplied by two, in coordinates (d,y).
rows = ((2,1),(-2,1),(0,2),(-2,-2),(1,2),(-1,2))
A = sum(2*s*i*i for s,(i,j) in zip(weights,rows))
B = sum(4*s*i*j for s,(i,j) in zip(weights,rows))
C = sum(2*s*j*j for s,(i,j) in zip(weights,rows))
det = 4*A*C-B*B
require(A > 0 and det > 0, 'positive Hessian')


def sub(p,q):
    return p[0]-q[0],p[1]-q[1]


def add(p,q):
    return p[0]+q[0],p[1]+q[1]


def mul(t,p):
    return t*p[0],t*p[1]


def cross(p,q):
    return p[0]*q[1]-p[1]*q[0]


def dot(p,q):
    return p[0]*q[0]+p[1]*q[1]


def edges(poly):
    return pairwise(poly+poly[:1])


def area(poly):
    return sum(cross(p,q) for p,q in edges(poly))/2


def triangle(poly):
    for p,q in pairwise(poly[1:]):
        t = (poly[0],p,q)
        if area(t) != 0:
            yield t


def cut(poly, levels):
    # Split on the zero line of an affine function evaluated at the vertices.
    low,high = [],[]
    for (p,q),(x,y) in zip(edges(poly),edges(levels)):
        if x <= 0:
            low.append(p)
        if x >= 0:
            high.append(p)
        if x*y < 0:
            z = add(p,mul(x/(x-y),sub(q,p)))
            low.append(z)
            high.append(z)
    return tuple(low),tuple(high)


def split(polys,fun):
    for p in polys:
        t = tuple(map(fun,p))
        if min(t) < 0 and max(t) > 0:
            yield from cut(p,t)
        else:
            yield p


def grid(residue,e,common=False):
    # For odd sides the larger period is also valid for the first colour.
    D = K(4 if e or common else 2)
    polys = [((Z,Z),(D,Z),(D,TWO),(Z,TWO))]
    if residue%2 == 0:
        # x and y-x in 1/4 Z, y in 1/2 Z, g,f,e in Z.
        # Also split at 2d in Z for ties of the two distances.
        divisors = [4,4,2,1,1,1]
        for i in range(1,4):
            polys = list(split(polys,lambda p:2*p[0]-i))
    else:
        divisors = [2,2,2,2,2,2] if common else [1]*6
    for k,((a,b),q) in enumerate(zip(rows,divisors)):
        j = residue if k == 3 else 0
        offset = 0
        if residue%2 and not common and (k >= 3 or not e):
            offset = 1
        aa,bb,cc = a*q,b*q,j*q-offset
        # A nonconstant line can cut the rectangle only between the extrema.
        tot = [aa*x+bb*y+cc for x,y in ((Z,Z),(D,Z),(D,TWO),(Z,TWO))]
        for s in range(fl(min(tot)/2)+1,fl(max(tot)/2)+1):
            if 2*s < max(tot):
                polys = list(split(polys,lambda p:aa*p[0]+bb*p[1]+cc-2*s))
    if residue%2 and (e or common):
        polys = list(split(polys,lambda p:signed(phase(*p,residue),residue)))
    require(all(area(p)>0 for p in polys) and sum(map(area,polys))==2*D,'partition')
    return polys, 2*D


def quad(p):
    x,y = p
    return A*x*x+B*x*y+C*y*y


def grad(p):
    x,y = p
    return (2*A*x+B*y, B*x+2*C*y)


def mean(ps):
    return tuple(sum(z)/len(ps) for z in zip(*ps))


def inside(poly,x):
    return all(cross(sub(q,p),sub(x,p)) >= 0 for p,q in edges(poly))


def affine(poly,v):
    p = poly[0]
    u = sub(poly[1],p)
    for s in poly[2:]:
        w = sub(s,p)
        jac = cross(u,w)
        if jac != 0:
            break
    require(jac>0,'polygon')
    def linear(t):
        return v(t)-quad(t)
    x,y = linear(poly[1])-linear(p),linear(s)-linear(p)
    z = ((x*w[1]-y*u[1])/jac, (u[0]*y-w[0]*x)/jac)
    c0 = linear(p)-dot(z,p)
    for t in (*poly,mean(poly)):
        require(dot(z,t)+c0 == linear(t),'quadratic piece')
    return z,c0


def extrema(poly,z):
    # Include edge critical points and the unconstrained critical point.
    u,v = z
    p = ((B*v-2*C*u)/det,(B*u-2*A*v)/det)
    if inside(poly,p):
        yield p
    for a,b in edges(poly):
        yield a
        h = sub(b,a)
        t = -dot(add(grad(a),z),h)/(2*quad(h))
        if 0 < t < 1:
            yield add(a,mul(t,h))


def odd_numerator(poly):
    # The positive heights y with 4y an odd integer.
    for a,b in edges(poly):
        x,y = a
        if 4*y == fl(4*y) and fl(4*y)%2:
            yield a
        if a[1] == b[1]:
            continue
        for k in (1,3,5,7):
            t = (K(k)/4-y)/(b[1]-y)
            if 0 < t < 1:
                yield add(a,mul(t,sub(b,a)))


def average_p(tri, v):
    # On a uniform triangle the means of lambda_i lambda_j (i != j) are 1/12.
    return sum(map(v,tri))/3 - sum(quad(sub(a,b)) for a,b in edges(tri))/12


def summary(residue, e, verbose=True):
    ps,total = grid(residue,e)
    @lru_cache(None)
    def v(p):
        return value(*p,residue,e)
    pts,special = set(),set()
    avg = K()
    for poly in ps:
        z,u = affine(poly,v)
        pts.update(extrema(poly,z))
        special.update(odd_numerator(poly))
        avg += sum(area(t)*average_p(t,v) for t in triangle(poly))
    avg /= total
    lo,hi,mid = min(pts,key=v),max(pts,key=v),max(special,key=v)
    target = -2*(sum(weights)+c)/3
    if residue%2==0:
        target += lm/3
    if residue%2==0 or e==0:
        require(avg==target,'mean')
    if verbose:
        print('residue',residue,'colour',e,'polygons',len(ps))
        for label,arg in [('minimum',lo), ('maximum',hi), ('odd numerator maximum',mid)]:
            print(label,dec(v(arg)),v(arg),'at',arg)
        print('mean',dec(avg),avg)
        if residue%2 and e:
            print('mean absolute parity term',dec((target-avg)/(4*lf)),(target-avg)/(4*lf))
    return v(lo),v(hi),v(mid),avg


def joint(residue=1):
    """Relative area on which the thin value exceeds the fat value."""
    cells,total = grid(residue,0,True)
    @lru_cache(None)
    def diff(p):
        return value(*p,residue,1)-value(*p,residue,0)
    win = K()
    mean_gain = K()
    for poly in cells:
        levels = tuple(map(diff,poly))
        require(sum(levels)/len(poly) == diff(mean(poly)), 'linear difference')
        require(min(levels)<0 or max(levels)>0,'no open tie')
        if max(levels) <= 0:
            continue
        part = poly if min(levels)>=0 else cut(poly,levels)[1]
        win += area(part)
        for t in triangle(part):
            mean_gain += area(t)*sum(map(diff,t))/3
    return win/total,mean_gain/total


def ratio(a,b,c,bits):
    # Relative area above zero under affine interpolation.
    # Return enclosing integer multiples of 1/2**bits.
    a,b,c = sorted((a,b,c))
    u = 1 << bits
    if c <= 0:
        return 0,0
    if a >= 0:
        return u,u
    if b <= 0:
        num,den = c*c, (c-a)*(c-b)
    else:
        den = (c-a)*(b-a)
        num = den-a*a
    return num*u//den, -(-num*u//den)


def triangle_positive(p,f,depth,bits=72):
    # From each vertex take the opposite edge, keeping its position.
    # Children have half-edge lengths and the same ordering of directions.
    R = 1 << bits
    lo = tuple(fl(R*f(v)) for v in p)
    cur = tuple(fl(R*quad(sub(p[(i+1)%3],p[(i+2)%3]))) for i in range(3))
    maxgap = (max(cur)+3)//3
    def visit(a,b,c,d,err):
        # At this depth scaled vertex heights lie in [a, a+err] etc.
        if max(a,b,c)+err <= 0:
            return 0,0
        if min(a,b,c) > maxgap:
            return R*4**d,R*4**d
        if d == 0:
            return (ratio(a-maxgap,b-maxgap,c-maxgap,bits)[0],
                    ratio(a+err,b+err,c+err,bits)[1])
        # Subtract an upper rounding of edge curvature for a lower bound.
        A = 2*(b+c)-cur[0]-1
        B = 2*(a+c)-cur[1]-1
        C = 2*(a+b)-cur[2]-1
        s=t=0
        for x,y,z in ((4*a,C,B),(C,4*b,A),(B,A,4*c),(A,B,C)):
            lower,upper = visit(x,y,z,d-1,4*err+1)
            s+=lower
            t+=upper
        return s,t
    a,b = visit(*lo,depth,1)
    return K(a)/(R*4**depth), K(b)/(R*4**depth)


def positive(e, depth=12):
    cells,total = grid(1,e)
    @lru_cache(None)
    def v(p):
        return value(*p,1,e)
    low = high = K()
    for cell in cells:
        for p in triangle(cell):
            a,b = triangle_positive(p,v,depth)
            low += a*area(p)
            high += b*area(p)
    return low/total,high/total
