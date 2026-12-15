"""Exact sample checks of the envelope calculation. Python 3.10+, no packages."""

from itertools import combinations, permutations, product
from random import Random

# Homogeneous polynomials over the field of size q and characteristic p.
# Coefficients reduced after each operation. Empty dictionary means zero.
ONE = {(0,0,0):1}
X = [{tuple(int(j==i) for j in range(3)):1} for i in range(3)]


def plus(*terms):
    q = {}
    for a in terms:
        for k,v in a.items():
            q[k] = (q.get(k,0)+v) % p
    return {k:v for k,v in q.items() if v}


def times(*terms):
    q = ONE
    for a in terms:
        if not isinstance(a,dict):
            if not a%p:
                return {}
            q = {k:(v*a)%p for k,v in q.items()}
            continue
        b = {}
        for (i,j,k),v in q.items():
            for (l,m,n),w in a.items():
                h = i+l, j+m, k+n
                b[h] = b.get(h,0)+v*w
        q = {h:z%p for h,z in b.items() if z%p}
    return q


def power(a,n):
    q = ONE
    while n:
        if n%2:
            q = times(q,a)
        n //= 2
        if n:
            a = times(a,a)
    return q


def minus(a,b):
    return plus(a,times(-1,b))


def divide(a,b):
    assert b
    r = a.copy()
    c = {}
    v = max(b)
    inv = pow(b[v],-1,p)
    while r:
        u = max(r)
        d = tuple(i-j for i,j in zip(u,v))
        assert min(d)>=0, ('nonzero remainder',u,v)
        t = (r[u]*inv)%p
        c[d] = t
        for k,val in b.items():
            w = tuple(i+j for i,j in zip(k,d))
            z = (r.get(w,0)-val*t)%p
            if z:
                r[w] = z
            else:
                r.pop(w,None)
    assert a == times(c,b)
    return c


def degree(a):
    if not a:
        return -1
    d, = {sum(e) for e in a}
    return d


def substitution(a,vs):
    xp = [{} for _ in range(3)]
    for j,z in enumerate(vs):
        xp[j][0] = ONE
        for i in range(1,degree(a)+1):
            xp[j][i] = times(xp[j][i-1],z)
    return plus(*(times(v,xp[0][x],xp[1][y],xp[2][z]) for (x,y,z),v in a.items()))


def partial(a,i):
    return {tuple(e-int(j==i) for j,e in enumerate(k)):(k[i]*v)%p
            for k,v in a.items() if k[i]%p}


def hessian(a):
    B = [[partial(partial(a,i),j) for j in range(3)] for i in range(3)]
    return plus(*(times((-1)**sum(w[i]>w[j] for i,j in combinations(range(3),2)),
                        *(B[i][w[i]] for i in range(3))) for w in permutations(range(3))))


def dot(a,b):
    return sum(i*j for i,j in zip(a,b))%p


def cross(a,b):
    return tuple((a[i-2]*b[i-1]-a[i-1]*b[i-2])%p for i in range(3))


def form(a):
    return plus(*(times(u,x) for u,x in zip(a,X)))


def chart(a):
    # A determinant-one change of variables with first row a.
    i = next(i for i,z in enumerate(a) if z)
    j,k = (i+1)%3,(i+2)%3
    b = tuple(int(l==j) for l in range(3))
    c = tuple(int(l==k)*pow(a[i],-1,p) for l in range(3))
    assert dot(a,cross(b,c))==1
    y,z = cross(c,a),cross(a,b)
    return tuple(plus(times(u,X[1]),times(v,X[2])) for u,v in zip(y,z)),(form(a),form(b),form(c))


def glue(lines,charts,data):
    g,T = {},ONE
    for l,(chart_in,chart_out),value in zip(lines,charts,data):
        delta = minus(value,substitution(g,chart_in))
        w = divide(delta,substitution(T,chart_in))
        g = plus(g,times(T,substitution(w,chart_out)))
        T = times(T,l)
    for (v,_),z in zip(charts,data):
        assert substitution(g,v)==z
    return g


def test(A):
    n = len(A)
    assert all(dot(a,cross(b,c)) for a,b,c in combinations(A,3))
    d = 2*(q+2-n)
    assert d>=2
    lines = [form(a) for a in A]
    charts = [chart(a) for a in A]
    F = times(*lines)
    pencil = minus(times(power(X[1],q),X[2]),times(X[1],power(X[2],q)))
    data = []
    for l,(v,_) in zip(lines,charts):
        h = substitution(divide(F,l),v)
        f = divide(pencil,h)
        data.append(times(f,f))
    G = glue(lines,charts,data)
    if d>=n:
        # Vary the extension off the dual lines.
        G = plus(G,times(F,power(plus(*X),d-n)))
    assert degree(G)==d
    Q = plus(*(power(l,q-1) for l in lines))
    DG = plus(*(times(power(X[i],q),partial(G,i)) for i in range(3)))
    B = divide(plus(DG,times(2,Q,G)),F)
    assert degree(B) in {-1,3*d//2-3}
    R = plus(hessian(G),times(2*(d-1)**2,B,B))
    assert degree(R) in {-1,3*d-6}
    quotients = [divide(substitution(R,c[0]),g) for c,g in zip(charts,data)]
    T = glue(lines,charts,quotients)
    J = divide(minus(R,times(G,T)),F)
    if n>3*d-6:
        assert not J
    return (n,d,degree(B),degree(T),degree(J))


def greedy():
    pts = [(1,i,j) for i,j in product(range(p),repeat=2)] + [(0,1,i) for i in range(p)]+[(0,0,1)]
    rng = Random(1031*p)
    rng.shuffle(pts)
    arc,secants = [],[]
    for a in pts:
        if all(dot(a,w) for w in secants):
            secants.extend(cross(a,b) for b in arc)
            arc.append(a)
    return arc


def is_conic(A):
    if len(A)<6:
        return True
    basis = {}
    for a in A:
        v = [a[i]*a[j]%p for i in range(3) for j in range(i,3)]
        for j in range(6):
            if v[j]:
                if j not in basis:
                    basis[j] = [x*pow(v[j],-1,p)%p for x in v]
                    break
                v = [(x-y*v[j])%p for x,y in zip(v,basis[j])]
    return len(basis)<6


if __name__=='__main__':
    print('prime type size d degB degT degJ  (-1 means zero)')
    count = 0
    for p in (5,7,11,13,17,19,23,29,31):
        q = p
        C = [(1,0,0)] + [(i*i%p,i,1) for i in range(p)]
        for drop in sorted({0,(p-1)//7,(p+6)//7}):
            A = C[drop:]
            assert is_conic(A)
            print(p,'conic',*test(A),flush=True)
            count += 1
        if p<=19:
            A = greedy()
            assert is_conic(A) or 7*len(A)<=6*(p+1)
            print(p,'conic' if is_conic(A) else 'other',*test(A),flush=True)
            count += 1
    print('PASS',count,'sample calculations')
