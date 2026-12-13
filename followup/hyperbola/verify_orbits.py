"""All finite checks for the orbit theorem. Python 3.10+, no packages."""
from fractions import Fraction as F
from itertools import combinations,product
from functools import lru_cache
from pathlib import Path
import sys
from pieces import chambers, walls, makepoly
from certify import keys, fill, cases, midpoint

def require(b,msg):
    if not b:raise ArithmeticError(msg)

def mixed():
    # A 3 by 2 rectangle. Same coordinates available at the four classes.
    patterns=[]
    for code in range(64):
        points=[divmod(i,2) for i in range(6) if code>>i&1]
        if any(sum(y==j for x,y in points)>2 for j in (0,1)):continue
        patterns.append((len(points),code,
                         tuple(sum(x-y==j for x,y in points) for j in range(-1,3)),
                         tuple(sum(x+y==j for x,y in points) for j in range(4))))
    require(max(p[0] for p in patterns)==4,"four per rectangle")
    P=[p for p in patterns if p[0]==4]
    good=[]
    def link(x,y,k):return all(i+j<=2 for i,j in zip(x[k],y[k]))
    for u,v,w,g in product(P,repeat=4):
        if link(u,v,2) and link(w,g,2) and link(u,w,3) and link(v,g,3):
            good.append(tuple(x[1] for x in (u,v,w,g)))
    require(good==[(51,51,51,51)],("forced corners",good))
    print("mixed equality forces four corners in every 3 by 2 rectangle")

def verify(m,engine):
    P=chambers()
    V={x for C in P for x in C}
    require((len(walls()),len(P),len(V))==(17,96,43),"decomposition")
    ks=keys(P)
    require(len(ks)==672,"keys")
    cached=fill(m,ks,"cache")
    if engine!='cache':
        fresh=fill(m,ks,engine)
        require(fresh==cached,"score replay")
    print("width",m,"scores checked",len(ks),"mode",engine,flush=True)
    @lru_cache(None)
    def score(x):
        return sum(t*cached[k] for k,t in cases(x).items())
    # A second decoding uses floor values on the open intervals of a chamber.
    def num(A,B):
        (x,i),(v,j),(w,k),(e,l)=A
        (z,f),(g,h),(y,r),(u,s)=B
        key=(i+2*r,s+2*j,f+2*k,l+2*h,(x-y)-(u-v),(u+v)-(e+g),(x+y)-(z+w),(z-w)-(e-g))
        return cached[key]
    special=0
    for C in P:
        calc=makepoly(C,num)
        for x in C:
            require(calc(x,x)==score(x),"vertex disagreement")
        for x,y in combinations(C,2):
            z=midpoint(x,y)
            require(calc(z,z)==score(z),"edge disagreement")
        def gap(x,y):
            return 6*(m-1+(x[0]+y[0])/2)-2*score(midpoint(x,y))+(score(x)+score(y))/2
        D=[[gap(x,y) for y in C] for x in C]
        rem=[r[i]+sum(min(0,t) for t in r) for i,r in enumerate(D)]
        if min(rem)<0:
            require(m==4,"exceptional width")
            require([x[0] for x in C]==[F(1,2),F(2,3),F(2,3),F(3,4),1],"special coordinates")
            require([[36*a for a in r] for r in D]==[
                [18,0,0,-9,-18],[0,4,0,3,0],[0,0,4,3,0],
                [-9,3,3,9,9],[-18,0,0,9,0]],"special matrix")
            require(C[0][:3]==(F(1,2),0,F(1,2)) and C[-1][:3]==(1,F(1,2),F(1,2)),"sharp edge")
            special+=1
        else:
            # Zero slack requires each coefficient at a positive remainder
            # to vanish, and equality of coefficients across negative pairs.
            zero={i for i,x in enumerate(rem) if x>0}
            for _ in C:
                zero|={i for i,r in enumerate(D) if any(r[j]<0 for j in zero)}
            rest=[x for i,x in enumerate(C) if i not in zero]
            require(all(gap(x,x)==0 for x in rest),"zero support")
            if m==3:
                require(all(gap(x,y)>0 for x,y in combinations(rest,2)),"strict pairs")
                require(all(x[:3] in ((0,F(1,2),F(1,2)),(F(1,2),0,F(1,2)),(F(1,2),1,F(1,2))) for x in rest),"width 3 zeros")
            else:require(all(x[0]==1 for x in rest),"width 4 zeros")
    require(special==(4 if m==4 else 0),"exception count")
    if m==3:
        require(max(score(x) for x in V if x[0]==1)==17,"three periods")
        require(score((F(0),F(1,2),F(1,2),F(1)))==12,"sharp two periods")
        for C in P:
            for x,y in combinations(C,2):
                if x[0]==y[0]==1:
                    require(2*score(midpoint(x,y))-(score(x)+score(y))/2<=17,"three-period face")
    print("17 walls, 96 chambers and 43 vertices checked. Exceptional matrices:",special)
    return score

if __name__=="__main__":
    mixed()
    for m in (3,4):
        verify(m,sys.argv[1] if len(sys.argv)>1 else "cache")
    print("PASS orbit checks")
