"""Exhaust the small example and check the capped martingale at every prefix.
All quantities entering the certificate comparison are rational.
The last displayed potential column is a floating illustration only.
"""
from fractions import Fraction as Q
from math import comb, log
from collections import Counter
from itertools import combinations,product


def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def example(n=5,m=6,e=0,verbose=True):
    V=[v for v in product(range(n),repeat=2) if sum(v)%2==e]
    sets=[s for s in combinations(V,m) if all(det(*w) for w in combinations(s,3))]
    if not sets: raise ValueError('empty example')
    C=Counter(frozenset(t) for s in sets for j in range(m+1) for t in combinations(s,j))
    def prob(A,x):
        if x in A: return Q()
        return Q(C[A|{x}],(m-len(A))*C[A])
    data=[Counter() for j in range(m)]
    charges=[Q() for j in range(m)]
    gate=Q(1,len(V))
    for A in C:
        j=len(A)
        if j==m:continue
        w=Q(C[A],len(sets)*comb(m,j))
        p={x:prob(A,x) for x in V}
        assert sum(p.values())==1
        for x,u in p.items():
            if u:data[j][u]+=w
        if j+1==m:continue
        for x in V:
            nxt={y:prob(A|{y},x) for y,v in p.items() if v}
            assert sum(p[y]*a for y,a in nxt.items())==p[x]
            assert sum(p[y]*min(a,gate) for y,a in nxt.items())<=min(p[x],gate)
            for y,a in nxt.items():
                if y==x or not p[x]:continue
                bad=[r for r in A if not det(x,y,r)]
                assert len(bad)<=1 and (not bad or not a)
                if bad:charges[j]+=w*p[y]*min(p[x],gate)
    def cap(p):
        return float(p)*(1+log(float(gate/p))) if p<=gate else float(gate)
    if verbose:print('n m parity sites sets',n,m,e,len(V),len(sets))
    for j,ctr in enumerate(data):
        assert sum(u*w for u,w in ctr.items())==1
        mass=sum(min(gate,u)*w for u,w in ctr.items())
        value=sum(float(w)*cap(u) for u,w in ctr.items())
        if j:
            assert mass<=prev
            assert old-value+1.e-10>=float(charges[j-1])
        if verbose:print('prefix',j,'capacity',mass,'blocked',charges[j],'potential',format(value,'.8f'))
        prev=mass;old=value
    return data


if __name__=='__main__':
    example()
    example(6,7,1)
    print('PASS')
