"""Small independent enumeration for the two shift models. Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd

S = [(u+w,v) for u,v in zip([4,4,5,7],[-3,-1,1,3]) for w in (0,2)]
R = 3


def need(ok):
    if not ok:
        raise ArithmeticError("example failed")


def direction(i,j,k):
    x,y=i
    u,v=j
    a,b=k
    if (v-y)*(a-x)!=(u-x)*(b-y):
        return None
    r,s=v-y,x-u
    d=gcd(r,s)
    if not d or not r or not s or abs(r)==abs(s):
        return None
    if r<0:
        d=-d
    return (r//d,s//d)


def xy(a):
    u,v=a
    return u+v,u-v


def expected(d):
    # Sum over occupied projected levels, using independent source rows.
    c,h=d
    e=1+int((c-h)%2==0)
    A,B=(c+h)//e,(c-h)//e
    need(gcd(A,B)==1)
    by=defaultdict(Counter)
    for u,v in S:
        for j in range(R):
            p=xy((u+j,v))
            need(c*p[0]+h*p[1]==e*(A*(u+j)+B*v))
            by[A*(u+j)+B*v][v]+=1
    m=0
    cube=0
    for line in by.values():
        m+=sum(a*b*c for a,b,c in combinations(line.values(),3))
        cube+=sum(line.values())**3
    need(6*m<=cube)
    return F(m,R**3),F(cube,R**3)


def enumerate_shifts(shared):
    idx=[v for u,v in S] if shared else list(range(len(S)))
    keys=sorted(set(idx))
    count=R**len(keys)
    sums=Counter()
    grouped=Counter()
    empty=Counter()
    meetings=Counter()
    collisions=0
    for t in product(range(R),repeat=len(keys)):
        data=dict(zip(keys,t))
        points=[xy((u+data[z],v)) for (u,v),z in zip(S,idx)]
        if len(set(points))<len(points):
            collisions+=1
        seen=defaultdict(Counter)
        for a,b,c in combinations(range(len(S)),3):
            if len({S[x][1] for x in (a,b,c)})<3:
                continue
            d=direction(points[a],points[b],points[c])
            if d:
                seen[d][tuple(sorted((idx[a],idx[b],idx[c])))]+=1
        for d,T in seen.items():
            need(max(T.values())<=(2 if shared else 1))
            sums[d]+=sum(T.values())
            grouped[d]+=len(T)
            empty[d]+=1
            for e,U in seen.items():
                if e!=d:
                    meetings[d]+=len(T.keys()&U.keys())
    for d in sums:
        m,cube=expected(d)
        need(m==F(sums[d],count))
        need(grouped[d]<=sums[d]<=(2 if shared else 1)*grouped[d])
        need(meetings[d]<=7*grouped[d])
    print("shared",shared,"outcomes",count,"with a collision",collisions,
          "possible directions",len(sums))
    for d in sorted(sums):
        print(d,"mean",F(sums[d],count),"grouped",F(grouped[d],count),
              "absent",F(count-empty[d],count),"same three",F(meetings[d],count))
    return {d:F(z,count) for d,z in sums.items()}


def example():
    for f in [lambda u,v:u, lambda u,v:v, lambda u,v:u+v, lambda u,v:u-v]:
        need(max(Counter(f(*x) for x in S).values())<=2)
    a=enumerate_shifts(False)
    b=enumerate_shifts(True)
    need(a==b)
    for h in range(2,18):
        for k in range(1,h):
            if gcd(k,h)!=1:
                continue
            for d in [(h,k),(h,-k),(k,h),(k,-h)]:
                need(expected(d)[0]==a.get(d,0))
    print("PASS shift counts, row grouping and parity coordinates")


if __name__=="__main__":
    example()
    S = [(u+w,v) for u,v in zip([6,7,8,9],[-6,-4,-1,2]) for w in (0,2)]
    example()
