"""Test the dimension step by forming the *uncancelled* restriction matrices.

Standard Python with assertions. In these binary forms the coefficient of
y^i z^(d-i) is stored at index i. The test uses small primes, not samples
of evaluations, and does not require a symbolic algebra package.
"""
from itertools import combinations
from random import Random


def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j] += x*y
    return [t%p for t in c]


def cross(x,y):
    return [(x[i-2]*y[i-1]-x[i-1]*y[i-2])%p for i in range(3)]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))%p


def chart(v):
    i = next(j for j,t in enumerate(v) if t)
    b = [int(j==(i+1)%3) for j in range(3)]
    c = [int(j==(i+2)%3)*pow(v[i],-1,p) for j in range(3)]
    assert dot(v,cross(b,c))==1
    return list(zip(cross(v,b),cross(c,v)))


def block(v,S,d):
    coords = chart(v)
    h = [1]
    for w in S:
        if w!=v:
            h = mul(h,[dot(w,c) for c in zip(*coords)])
    delta = [0]*(p+2)
    delta[1],delta[p] = -1,1
    hh,tt = mul(h,h),mul(delta,delta)
    powers = []
    for c in coords:
        powers.append([[1]])
        for _ in range(d):
            powers[-1].append(mul(powers[-1][-1],c))
    m = [mul(mul(powers[0][i],powers[1][j]),powers[2][d-i-j])
         for i in range(d+1) for j in range(d+1-i)]
    return zip(*([mul(hh,c) for c in m]+[mul([-x for x in tt],c) for c in m]))


def C(d):
    return (d+1)*(d+2)//2


def dim(S,d):
    pivots = {}
    for i,v in enumerate(S):
        r0 = len(pivots)
        for w in block(v,S,d):
            row = list(w)
            for k in range(len(row)):
                if row[k]:
                    if k in pivots:
                        row = [(a-row[k]*b)%p for a,b in zip(row,pivots[k])]
                    else:
                        inverse = pow(row[k],-1,p)
                        pivots[k] = [a*inverse%p for a in row]
                        break
        assert len(pivots)-r0 <= max(0,d+2*poles[v]-i+1)
    n = 2*C(d)-len(pivots)
    assert n>=C(d)-2*sum(poles.values())
    return n


def run(S):
    global poles
    M = p+2
    assert len(S)==len(set(S))==M
    rich = {frozenset(v for v in S if not dot(v,cross(x,y))) for x,y in combinations(S,2)}
    rich = [l for l in rich if len(l)>=3]
    poles = {v:sum(len(l)-2 for l in rich if v in l) for v in S}
    J = sum(poles.values())
    odd = J+sum(len(l)%2 for l in rich)
    assert odd>=2*p-2
    e = next((d for d in range(M) if dim(S,d)),M)
    v = dim(S,M-1)
    if e<M:
        assert v<=C(M-1-e)+C(e-1)
        assert e*(M-e)<=2*J
    print(p,odd,J,e,v,sorted(map(len,rich)),flush=True)


if __name__=='__main__':
    rng = Random(4301)
    print('prime, odd secants, J, minimal degree, dimension at M-1, rich sizes')
    for p in (3,5,7,11,13):
        allpts = ([(1,x,y) for x in range(p) for y in range(p)]
                  +[(0,1,x) for x in range(p)]+[(0,0,1)])
        conic = [(1,t,t*t%p) for t in range(p)]+[(0,0,1)]
        minimal = conic+[(0,1,0)]
        run(minimal)
        rng.shuffle(minimal)
        run(minimal)
        run(conic+[(1,0,next(t for t in range(1,p) if pow(-t,(p-1)//2,p)==p-1))])
        for _ in range(3):
            run(rng.sample(allpts,p+2))
        if p==7:
            run([(0,1,0),(0,1,1),(0,0,1)]+[(1,x,y) for x,y in
                [(0,0),(1,2),(2,5),(4,6),(5,4),(6,3)]])
    print('PASS 31 matrix calculations')
