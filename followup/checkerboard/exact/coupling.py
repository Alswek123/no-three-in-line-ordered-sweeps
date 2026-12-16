"""The checkerboard instance. Recover the weights from the geometry alone.

Standard library only. Arithmetic is in Q[w]/(w^3 - 24 w + 14), 4 < w < 5.
The first check uses endpoint jumps. The second integrates powers directly.
"""
from algebra import K, w, a, b, q

r = K(1)/6
vertices = [
    (0, r), (4*r-a, 4*r), (r, 0), (r, 3*r), (2*r, r), (2*r, 4*r),
    (q-1, 1), (4*r, 0), (4*r, 4*r+b), (4*r, 5*r), (4*r+b, 4*r),
    (1, 0), (1, 3*r)
]
links = 'AB AD AF AI BD BG BJ DG DI FI FJ GI GJ CK CM EH EL HK HM KL KM'.split()
bands = [[(0,1)], [(0,1)], [(-a,-b),(b,q)]]
groups = [(0,), (1,), (2,3)]


def scalar(k):
    return K(k) if isinstance(k,int) else k


def require(test, label):
    if not test:
        raise ValueError(label)


def projection(v):
    x,y = [scalar(t) for t in vertices[ord(v)-65]]
    return (x,y,x+y,x-y)


def recover(edges):
    # Oriented jumps at both ends, one column per segment.
    n = len(edges)
    rhs = {(g, scalar(z)): sign for g,ints in enumerate(bands)
           for l,h in ints for z,sign in [(l,1),(h,-1)]}
    keys = sorted(set(rhs) | {(min(j,2),z) for e in edges for p in e
                              for j,z in enumerate(p)})
    eq = {k:[K()]*n + [scalar(rhs.get(k,0))] for k in keys}
    for i,(u,v) in enumerate(edges):
        for j,(x,y) in enumerate(zip(u,v)):
            require(y != x, ('constant projection', i,j))
            eq[min(j,2),x][i] += 1/(y-x)
            eq[min(j,2),y][i] -= 1/(y-x)
    A = [r[:] for r in eq.values()]
    for j in range(n):
        k = next(i for i in range(j,len(A)) if A[i][j] != 0)
        A[k],A[j] = A[j],A[k]
        A[j] = [x/A[j][j] for x in A[j]]
        for i,row in enumerate(A):
            if i!=j and row[j]!=0:
                A[i] = [x-row[j]*y for x,y in zip(row,A[j])]
    masses = [v[-1] for v in A[:n]]
    require(min(masses)>0 and sum(masses)==1,'weights')
    require(all(sum(z*p for z,p in zip(row,masses))==row[-1]
                for row in eq.values()), 'all jump equations')
    print('PASS',len(keys),'jump rows, rank',n,'positive masses summing to 1')
    return masses


def moments(edges, masses):
    # A piecewise constant density on d intervals is determined by its
    # moments of orders 0,...,d-1. A nonzero difference would have at
    # most d-1 sign changes. A polynomial with exactly those sign changes
    # would then pair nontrivially with it.
    count = []
    for js,ints in zip(groups,bands):
        def inside(x,y):
            return any(l<=min(x,y)<=max(x,y)<=h for l,h in ints)
        require(all(inside(p[j],s[j]) for p,s in edges for j in js), 'support')
        knots = {v[j] for e in edges for v in e for j in js}
        knots |= {scalar(x) for i in ints for x in i}
        d = len(knots)-len(ints)
        count.append(d)
        for k in range(1,d+1):
            # k times the (k-1)st moment of a uniform segment projection.
            def power(x):
                z = K(1)
                for _ in range(k):
                    z *= x
                return z
            obtained = sum(m*sum((power(y[j])-power(x[j]))/(y[j]-x[j])
                                 for j in js) for (x,y),m in zip(edges,masses))
            target = sum(power(scalar(h))-power(scalar(l)) for l,h in ints)
            require(obtained==target, ('moment',js,k-1))
    require(count==[7,6,12], 'piece counts')
    print('PASS integrated moments on piece counts',count)


def check():
    require(4<w<5 and w*w*w-24*w+14==0, 'cubic')
    require(0<b<a<1<q, 'intervals')
    require(a+q-2*b==2 and q*q-a*a==2 and a*a*a+q*q*q-2*b*b*b==4,
            'three moments')
    require(12*b*b*b+24*b*b+8*b-1==0, 'rescaled cubic')
    edges = [(projection(x),projection(y)) for x,y in links]
    masses = recover(edges)
    moments(edges,masses)
    print('Weights in link order, (x+y*w+z*w^2)/d')
    for tag, m in zip(links,masses):
        print(tag,*m.parts())


if __name__=='__main__':
    check()
