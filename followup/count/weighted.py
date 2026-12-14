"""Verified integrals for weighted entropy potentials, using integers."""
from fractions import Fraction as Q
from math import comb, lcm, isqrt
from pathlib import Path



def scale(a, c):
    return {z:v*c for z,v in a.items()}


def add(*fs):
    out = {}
    for f in fs:
        for z,c in f.items():
            out[z] = out.get(z,0) + c
    return {k:v for k,v in out.items() if v}


def prod(a,b):
    out = {}
    for (i,j),c in a.items():
        for (k,h),d in b.items():
            z = (i+k,j+h)
            out[z] = out.get(z,0) + c*d
    return out


def legendre(i):
    # Coefficients of P_i(2t-1).
    return [(-1)**(i-j)*comb(i,j)*comb(i+j,j) for j in range(i+1)]


def input_table(path):
    raw = list(map(int,Path(path).read_bytes().split()))
    p,q,d = raw[:3]
    if d<=0 or p<1 or q<1 or len(raw)!=3+(p+1)*(q+1):
        raise ValueError("invalid shape")
    pol = {}
    for i in range(p+1):
        for j in range(q+1):
            c = raw[3+i*(q+1)+j]
            pol = add(pol,{(u,v):c*x*y for u,x in enumerate(legendre(i))
                                      for v,y in enumerate(legendre(j))})
    if pol[0,0]<=0:
        raise ValueError("nonpositive g at origin")
    start = Q(sum((-1)**i*raw[3+i*(q+1)] for i in range(p+1)), d)
    return pol,p,q,d,start


def controls(g,p,q,d):
    # g is the integer coefficient array for d times the derivative profile.
    a = add({(0,0):d}, {(i,j):-(1+i)*v for (i,j),v in g.items()},
            {(i-1,j):i*v for (i,j),v in g.items() if i})
    b = 3*lcm(*range(1,q+2))
    ant = {(i,j+1): v*(b//(3*(j+1))) for (i,j),v in a.items()}
    dg = {(i,j-1): j*v for (i,j),v in g.items() if j}
    h = add(scale(prod(a,g),b),scale(prod(ant,dg),-1))
    g2 = prod(g,g)
    g4 = prod(g2,g2)
    return h,g4,b


def chart(f,order,reflected):
    # Common multiplier 2^order. Substitute x^2/2 or 1-x^2/2.
    out = {}
    for (i,j),a in f.items():
        if not reflected:
            out[2*i,j] = a << (order-i)
        else:
            for k in range(i+1):
                out[2*k,j] = out.get((2*k,j),0)+((-1)**k*comb(i,k)*a << (order-k))
    return out


def bern_dual(f,m,n):
    # Power to tensor Bernstein basis of bidegree (m,n).
    r = lcm(*(comb(m,i) for i in range(m+1)))
    s = lcm(*(comb(n,j) for j in range(n+1)))
    a = [[f.get((i,j),0)*(r//comb(m,i))*(s//comb(n,j))
          for j in range(n+1)] for i in range(m+1)]
    if any(i>m or j>n or min(i,j)<0 for i,j in f):
        raise ValueError("unexpected degree")
    a = [[sum(comb(j,k)*row[k] for k in range(j+1)) for j in range(n+1)] for row in a]
    a = [[sum(comb(i,k)*a[k][j] for k in range(i+1)) for j in range(n+1)] for i in range(m+1)]
    return a,r*s


def split(rows):
    # de Casteljau at 1/2 in the row variable, multiply controls by 2^degree.
    n = len(rows)-1
    l,r = [],[]
    for j in range(n,-1,-1):
        l.append([a << j for a in rows[0]])
        r.append([a << j for a in rows[-1]])
        rows = [[x+y for x,y in zip(a,b)] for a,b in zip(rows,rows[1:])]
    return l,r[::-1]


def leaves(a,dt,ds):
    if dt:
        for h in split(a):
            yield from leaves(h,dt-1,ds)
    elif ds:
        yield from leaves(list(zip(*a)),ds,0)
    else:
        yield a


def certified(path,c=Q(2),K=Q(39,25),dt=4,ds=4):
    g,p,q,d,start = input_table(Path(__file__).with_name(path))
    h,g4,b = controls(g,p,q,d)
    m,n = 8*p+2,4*q
    z = 10**10
    total = cells = 0
    for reflected in (False,True):
        u,du = bern_dual(chart(h,4*p,reflected),m,n)
        f = chart(g4,4*p,reflected)
        v,dv = bern_dual(prod({(0,0):2,(2,0):-1},f),m,n)
        if du!=dv:
            raise ValueError("scale")
        D = du << (4*p + dt*m + ds*n)
        # Controls for H are x/(D*b*d^2), controls for Y are y/(D*d^4).
        # Round sqrt(H_+^3/Y) upwards to a multiple of 1/z.
        for U,V in zip(leaves(u,dt,ds),leaves(v,dt,ds),strict=True):
            for xs,ys in zip(U,V,strict=True):
                for x,y in zip(xs,ys,strict=True):
                    if y<=0:
                        raise ValueError((reflected,cells,'nonpositive denominator control'))
                    if x>0:
                        total += 1+isqrt(z*z*x*x*x//(b**3*y))//(D*d)
                    cells += 1
    if cells != (2 << (dt+ds))*(m+1)*(n+1):
        raise ValueError("incomplete integration")
    beta = Q(4*total,z*cells)
    coeff = 1+isqrt(4*z*z*K.denominator//(27*K.numerator))
    result = c*start+Q(coeff,z)*beta
    print(path, 'controls', cells, 'start', c*start, 'U <=',
          -(-result*10**9//1), '/ 1000000000',flush=True)
    return result


if __name__ == "__main__":
    from potential import check
    check()
    for name,c,k,goal in [
        ('v2.dat', Q(2), Q(39,25), 1087),
        ('v1.dat', Q(1), Q(39,25), 796),
        ('vc.dat', Q(1577,1000), Q(78,25), 798),
    ]:
        if certified(name,c,k)>=Q(goal,1000):
            raise ValueError(name)
    print('PASS weighted bound')
