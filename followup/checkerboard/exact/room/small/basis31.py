"""A 31-triangle certificate in the ordered cubic field.
Only the Python standard library is required. Use Python 3.10 or newer.
"""
from itertools import combinations, pairwise
from pathlib import Path
from functools import lru_cache
from algebra import K, a, b, q

Z, U = K(0), K(1)
m, n = (q-b)/2, (q+b)/2
r, c = 1-n, q-1
minus = [(Z,b), (Z,a), (1-a,U), (c,U), (m,n),
         (Z,r), (Z,c), (b,m), (r,r+b)]
plus = [(b,Z), (n,m), (U,c), (U,Z), (r,Z), (c,Z), (m,r), (U,b)]
lists = ["012 018 024 025 026 058 127 146 147 178 234 237 258 346 348 467 568",
         "012 013 014 047 057 123 125 126 136 137 156 347 367 567"]
groups = [minus, plus]
sizes = [5,4]


def area(p,u,v):
    x,y = p
    return (u[0]-x)*(v[1]-y)-(u[1]-y)*(v[0]-x)


@lru_cache(None)
def project(p):
    x,y = p
    return x,y,x+y,x-y


def geometry():
    assert a+b > m
    all_tri, selected = [], []
    for j,points in enumerate(groups):
        assert len(set(points)) == len(points)
        hull = points[:sizes[j]]
        for x,y in points:
            assert 0 <= x <= 1 and 0 <= y <= 1 and b <= x+y <= q
            if j == 0:
                assert -a <= x-y <= -b
            else:
                assert b <= x-y <= q
            assert all(area(u,v,(x,y)) <= 0 for u,v in zip(hull,hull[1:]+hull[:1]))
        for i,k,l in combinations(range(len(points)),3):
            tri = points[i],points[k],points[l]
            if area(*tri) == 0:
                continue
            tag = ('-+'[j])+str(i)+str(k)+str(l)
            all_tri.append((tag,tri))
            if tag[1:] in lists[j].split():
                selected.append(len(all_tri)-1)
    assert len(all_tri)==130 and len(selected)==31
    return all_tri, selected


@lru_cache(None)
def heights(tri,j):
    return tuple(sorted(project(p)[j] for p in tri))


@lru_cache(None)
def value(knots,x):
    l,m,h = knots
    if x <= l or x >= h:
        return Z
    if x < m:
        return 2*(x-l)/((m-l)*(h-l))
    return 2*(h-x)/((h-m)*(h-l))


def system(table):
    rows = []
    for js in [(0,), (1,), (2,3)]:
        levels = sorted({project(p)[j] for group in groups for p in group for j in js})
        assert len(levels) == (8,9,17)[js[0]]
        if len(js)>1:
            assert levels[0]==-a and levels[-1]==q
            assert [-b,b]==[x for x in levels if -b<=x<=b]
        else:
            assert levels[0]==0 and levels[-1]==1
        for l,h in pairwise(levels):
            if len(js)>1 and l == -b:
                assert h==b
                continue
            for x in [(2*l+h)/3,(l+2*h)/3]:
                rows.append([sum((value(heights(t,j),x) for j in js),Z) for _,t in table])
    assert len(rows)==60
    return rows


def reduce_system(rows, basis):
    # Exact Gauss-Jordan elimination in the prescribed pivot columns.
    R = [row+[U] for row in rows]
    piv = []
    ids = list(range(len(R)))
    for k,j in enumerate(basis):
        i = next(i for i in range(k,len(R)) if R[i][j]!=0)
        R[k],R[i] = R[i],R[k]
        ids[k],ids[i] = ids[i],ids[k]
        piv.append(ids[k])
        d = R[k][j].inv()
        R[k] = w = [x*d for x in R[k]]
        nz = [h for h,x in enumerate(w) if x!=0]
        for i,v in enumerate(R):
            if i!=k and v[j]!=0:
                u = v[j]
                for h in nz:
                    v[h] -= u*w[h]
    assert all(all(z==0 for z in row) for row in R[len(basis):])
    assert all(R[i][j]==int(i==k) for i in range(len(basis)) for k,j in enumerate(basis))
    return R[:len(basis)], piv


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),Z)


def check(A,w):
    assert all(t>=0 for t in w)
    assert sum(w,Z)==1
    assert all(dot(row,w)==1 for row in A)


def basis_case():
    table, basis = geometry()
    A = system(table)
    R, piv = reduce_system(A,basis)
    w = [Z]*len(table)
    for j,row in zip(basis,R):
        w[j] = row[-1]
    check(A,w)
    assert all(w[j] > K(17)/10000 for j in basis)
    print('PASS 17 points, 130 uniform triangles, 60 tests, rank 31')
    print('PASS independent positive basis, smallest probability above 17/10000')
    fan = {'-012','-024','-234','+013','+123'}
    vol = [2*w[j]/absK(area(*t)) for j,(name,t) in enumerate(table) if name in fan]
    assert len(vol)==5 and min(vol)>U/150
    print('PASS five covering triangles, density above 1/150')
    return table,A,basis,R,piv,w


def absK(t):
    return -t if t<0 else t


def all_case(A,basis,R):
    u = U/20000
    out = [u]*130
    for j,row in zip(basis,R):
        out[j] += row[-1] - u*sum(row[:-1],Z)
    check(A,out)
    assert min(out)==u
    print('PASS single fixed-basis correction, all 130 probabilities at least 1/20000')


def ramp_cost(t):
    return min(heights(t,j)[2]-heights(t,j)[0] for j in range(4))


def solve(G,rhs):
    # Positive definite on the selected rows at each step.
    B = [row+[y] for row,y in zip(G,rhs)]
    for i,row in enumerate(B):
        assert row[i] > 0
        f = row[i].inv()
        B[i] = row = [x*f for x in row]
        for z in B[i+1:]:
            s = z[i]
            if s != 0:
                for j in range(i,len(z)):
                    z[j] -= s*row[j]
    out = [Z]*len(B)
    for i in reversed(range(len(B))):
        out[i] = B[i][-1]-dot(B[i][:-1],out)
    return out


def canonical_rows(A):
    # Forward row elimination on the entire dictionary in its natural order.
    rows, indices = {}, []
    for i, row in enumerate(A):
        v = row.copy()
        for j in range(len(v)):
            if v[j]==0:
                continue
            if j not in rows:
                rows[j] = [x/v[j] for x in v]
                indices.append(i)
                break
            d = v[j]
            for h,x in enumerate(rows[j]):
                if x!=0:
                    v[h] -= d*x
    assert len(indices)==31
    return indices


def indispensable(table,A):
    # Each price vector separates the target from every triangle
    # not having that point as one of its three vertices.
    fn = Path(__file__).with_name('prices17.txt')
    cuts = {}
    for line in fn.read_text(encoding='ascii').splitlines():
        label,*items = line.split()
        assert len(items)%2==0 and label not in cuts
        y = [0]*len(A)
        for j,v in zip(items[::2],items[1::2]):
            assert 0<=int(j)<len(A) and y[int(j)]==0
            y[int(j)]=int(v)
        cuts[label]=y
    assert len(cuts)==17
    bounds=[]
    for i, pts in enumerate(groups):
        for k,p in enumerate(pts):
            y = cuts['-+'[i]+str(k)]
            assert sum(y)<0
            charges = [dot(col,y) for col in zip(*A)]
            assert min(z for z,(_,t) in zip(charges,table) if p not in t)>=0
            assert min(charges)<0
            bounds.append(sum(y)/min(charges))
    assert min(bounds)>U/100000
    print('PASS 17 separating functionals, every vertex is necessary')


def alternative(table,A):
    piv = canonical_rows(A)
    # This fit never uses the 31 triangle indices.
    d = [ramp_cost(t) for _,t in table]
    assert min(d)>0
    u = U/10000
    b = [U-u*sum(row,Z) for row in A]
    I = list(range(len(table)))
    count = []
    while True:
        count.append(len(I))
        B = [[A[i][k] for k in I] for i in piv]
        C = [[t*d[k] for t,k in zip(row,I)] for row in B]
        G = [[dot(row,col) for col in B] for row in C]
        v = solve(G,[b[i] for i in piv])
        z = [dot(v,col) for col in zip(*C)]
        assert all(dot(z,(row[k] for k in I))==h for row,h in zip(A,b))
        assert not any(t==0 for t in z)
        if min(z)>0:
            break
        I = [k for k,t in zip(I,z) if t>0]
    assert count==[130,101,75,62,54,42,41]
    w = [u]*130
    for k,t in zip(I,z):
        w[k] += t
    check(A,w)
    assert min(w)==u
    print('PASS width-weighted fits',*count)
    print('PASS all 130 probabilities at least 1/10000')


if __name__ == '__main__':
    table,_ = geometry()
    A = system(table)
    alternative(table,A)
    indispensable(table,A)
    table,A,basis,R,piv,w = basis_case()
    all_case(A,basis,R)
