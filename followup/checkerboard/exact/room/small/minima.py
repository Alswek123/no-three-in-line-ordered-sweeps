"""Sharp minimum incidence at all 17 points. Standard library only."""
from pathlib import Path
from basis31 import K, Z, U, groups, geometry, system, canonical_rows, dot, check


def bounds_of(x):
    assert 0 < x <= 1
    l = 0
    r = 10**10
    while l+1<r:
        m = (l+r)//2
        if x*10**10>=m:
            l = m
        else:
            r = m
    assert l<x*10**10<l+1
    return l


def price(B,cols,objective):
    # Form [A_basis | 1 | I] and reduce to [I | weights | inverse].
    n = len(cols)
    assert n==len(set(cols))==len(B)
    M = [[row[j] for j in cols]+[U]+[K(int(i==h)) for h in range(n)]
         for i,row in enumerate(B)]
    for k in range(n):
        i = next(i for i in range(k,n) if M[i][k]!=0)
        M[k],M[i] = M[i],M[k]
        d = M[k][k].inv()
        M[k] = w = [x*d for x in M[k]]
        nz = [h for h,x in enumerate(w) if x!=0]
        for i,v in enumerate(M):
            if i!=k and v[k]!=0:
                u = v[k]
                for h in nz:
                    v[h] -= u*w[h]
    w = [Z]*len(objective)
    for k in range(n):
        w[cols[k]] = M[k][n]
        assert w[cols[k]]>0
    y = [sum((M[i][n+1+k] for i,j in enumerate(cols) if objective[j]),Z)
         for k in range(n)]
    return w,y


def sharp(table,A):
    piv = canonical_rows(A)
    B = [A[j] for j in piv]
    idx = {name:j for j,(name,_) in enumerate(table)}
    source = Path(__file__).with_name('extreme.txt')
    names = [line.split() for line in source.read_text(encoding='ascii').splitlines()]
    bases = {s[0]:[idx[t] for t in s[1:]] for s in names}
    assert len(bases)==len(names)==17
    totals = []
    for i,G in enumerate(groups):
        for k,p in enumerate(G):
            label = '-+'[i]+str(k)
            c = [int(p in t) for _,t in table]
            J = bases[label]
            w,y = price(B,J,c)
            check(A,w)
            for col,cap in zip(zip(*B),c):
                assert dot(col,y) <= cap
            v = dot(w,c)
            assert v==sum(y,Z)
            assert v>U/180
            print(label,'sharp minimum  0.%010d ...'%bounds_of(v), flush=True)
            totals.append(v)
    assert min(totals)==totals[1]
    return totals


if __name__=='__main__':
    table,_ = geometry()
    sharp(table,system(table))
    print('PASS exact primal and dual certificates for all 17 vertices')
