"""Repeat the finite search for the 720-site certificate. Uses Python's
random.Random with fixed seeds. This heuristic is separate from the general
construction in the paper. The coordinates alone suffice for check.py.
"""
from pathlib import Path
from random import Random
from math import gcd
from collections import Counter

P=[0,7,4,1,6,3,2,5,8]
CY=[-31,-30,-19,-18,-7,-6,6,7,18,19,30,31]
B=60
S=[y for y in range(-2*B,2*B+1) if y%3]
def primitive(a,b):
    x,y=b[0]-a[0],b[1]-a[1]
    d=gcd(x,y)
    if x<0 or (x==0 and y<0):
        d=-d
    return x//d,y//d

def try_points(N,seed):
    rng=Random(seed)
    A=[]
    D=[]
    X,Y=set(),set()
    def test(L):
        if any(not (0<=x<N and 0<=y<N) or x in X or y in Y for x,y in L):return False
        if min(len({x for x,y in L}),len({y for x,y in L}))!=len(L):return False
        for i,p in enumerate(A):
            s=set()
            for q in L:
                u=primitive(p,q)
                if u in s or u in D[i]:return False
                s.add(u)
        for x,y in L:
            q=x,y
            X.add(x);Y.add(y)
            s=set()
            for i,p in enumerate(A):
                u=primitive(p,q)
                D[i].add(u)
                s.add(u)
            A.append(q);D.append(s)
        return True
    aff=[]
    # Each successful trial adds one affine copy of the nine-site pattern.
    for z in CY:
        for _ in range(7000):
            a,b=rng.randrange(-45,46),rng.randrange(-45,46)
            if not a+b:continue
            i=rng.randrange(0,N)
            L=[(i+a*(k-4)+b*(t-4),i+a*(k-4)+b*(t-4)+6*(z+t-k)) for k,t in enumerate(P)]
            if test(L):
                aff.append([z,i,a,b])
                break
        else:
            return len(A),None
    # Two anchors for each allowed noncore displacement.
    Ls=S*2
    rng.shuffle(Ls)
    for d in Ls:
        T=[x for x in range(N) if x not in X and 0<=x+2*d<N and x+2*d not in Y]
        rng.shuffle(T)
        if not any(test([(x,x+2*d)]) for x in T):
            return len(A),None
    return len(A),(aff,A)


def complete(N,anchor,seed=1,threshold=4):
    aff,A=anchor
    orig=list(map(tuple,A))
    rng=Random(seed)
    X=set(range(N))-{x for x,y in orig}
    Y=set(range(N))-{y for x,y in orig}
    choices={x:[y for y in range(N) if y in Y and (y-x)%2==0 and (y-x)//2 in S] for x in sorted(X)}
    inv={y:[x for x in sorted(X) if y in choices[x]] for y in Y}
    cap=Counter({2*d:threshold-2 for d in S})
    W={}
    R={}
    def base(x,y):
        return y-x in cap and cap[y-x]>0
    def ok(x,y):
        p=x,y
        s={}
        for t in orig:
            k=primitive(p,t)
            s[k]=s.get(k,0)+1
            if s[k]>=threshold:return False
        for t in W.items():
            k=primitive(p,t)
            s[k]=s.get(k,0)+1
            if s[k]>=threshold:return False
        return True
    def put(x,y):
        W[x]=y;R[y]=x
        cap[y-x]-=1
    def pop(x,y):
        del W[x];del R[y]
        cap[y-x]+=1
    def solve(x,d,seen):
        # Choose an unused target or replace a chain of previous edges.
        nonlocal checks
        a=[y for y in choices[x] if y not in R and base(x,y)]
        b=[y for y in choices[x] if y in R and R[y] not in seen and base(x,y)]
        rng.shuffle(a);rng.shuffle(b)
        for y in a:
            checks+=1
            if checks>1500:return False
            if ok(x,y):
                put(x,y);return True
        if d<=0:return False
        for y in b:
            checks+=1
            if checks>1500:return False
            u=R[y]
            pop(u,y)
            if ok(x,y):
                put(x,y)
                if solve(u,d-1,seen|{u}):return True
                pop(x,y)
            put(u,y)
        return False
    while X:
        ns=[(sum(y not in R and base(x,y) for y in choices[x]),x) for x in X]
        nn,x=min(ns)
        a=[y for y in choices[x] if y not in R and base(x,y)]
        a.sort(key=lambda y:(sum(xx in X and base(xx,y) for xx in inv[y]),-cap[y-x],rng.random()))
        for y in a:
            if ok(x,y):
                put(x,y);break
        else:
            checks=0
            if not solve(x,8,{x}):
                return len(X),None
        X.remove(x)
    return 0,orig+list(W.items())


def table(points):
    where=sorted(range(len(points)),key=lambda i:points[i][0])
    out=['x\ty\tclass\tcopy\tindex\tinteger\ttwice_weight']
    for i in where:
        x,y=points[i]
        if i<108:
            j,k=divmod(i,9)
            tok=['core',j,k,int(k in (0,1,2,4,5,8)),1 if k in (1,3,6,7) else 2]
        elif i<428:
            tok=['anchor','-','-',1,2]
        else:
            tok=['other','-','-',0,0]
        out.append('\t'.join(map(str,[x,y]+tok)))
    return '\n'.join(out)+'\n'


if __name__=='__main__':
    count,anchor=try_points(720,39)
    if count!=428 or anchor is None:
        raise RuntimeError("seed 39 did not produce the core")
    z,L=complete(720,anchor,1)
    if z!=0 or L is None:
        raise RuntimeError("seed 1 failed")
    if table(L)!=(Path(__file__).parent/'board.tsv').read_text(encoding='ascii'):
        raise RuntimeError("this Python version found a different table")
    print("Matched board.tsv. The affine parameters (z,i,a,b) are")
    for item in anchor[0]:
        print(*item)
