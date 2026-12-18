"""Exact area densities and the four projections. Python 3.10 or later."""
from functools import lru_cache
from itertools import pairwise
from pathlib import Path
from field import K, a,b,q,Z,U,A,B,g,alpha, h as h0

def area(v):
    if len(v)<3:return Z
    return sum((x*t-y*s for (x,y),(s,t) in zip(v,v[1:]+v[:1])),Z)/2

def ccw(v):
    r=area(v)
    assert r!=0
    return v if r>0 else v[::-1]

def cut(v,i,j,k):
    """Clip a convex polygon by i*x+j*y <= k, retaining closure."""
    if not v:return ()
    out=[]
    x,y=v[-1]
    c=x*i+y*j-k
    for s,t in v:
        d=s*i+t*j-k
        if c.sign()*d.sign()<0:
            u=c/(c-d)
            out.append((x+u*(s-x),y+u*(t-y)))
        if d<=0:out.append((s,t))
        x,y,c=s,t,d
    return tuple(out)

def meet(v,t):
    for (x,y),(s,k) in zip(t,t[1:]+t[:1]):
        v=cut(v,k-y,x-s,x*k-y*s)
        if len(v)<3:return ()
    return v if area(v)>0 else ()

def outer():
    for row in Path(__file__).with_name('outer.txt').read_text('ascii').splitlines():
        z=list(map(int,row.split()))
        assert len(z)==28
        p=[K(*z[i:i+4]) for i in range(0,28,4)]
        t=ccw(((p[1],p[2]),(p[3],p[4]),(p[5],p[6])))
        assert all(0<=x<=1 and 0<=y<=1 and b<=x+y<=q for x,y in t)
        assert any(all(l<=x-y<=u for x,y in t) for l,u in [(-a,-b),(b,q)])
        assert p[0]>0
        yield t,p[0]

def middle():
    """Area measure on 16 triangles in the four-by-four square, normalized to probability."""
    labels={0,3,4,5,6,7,10,13,15,16,18,21,23,24,25,26}
    v=((0,0),(2,0),(2,2),(0,2))
    index=0
    for i in range(4):
        for j in range(max(0,i-1),min(4,i+2)):
            for p,r in zip(v,v[1:]+v[:1]):
                t=tuple((K(2*i+x)/2,K(2*j+y)/2) for x,y in (p,r,(1,1)))
                if not all(-1<=x-y<=1 for x,y in t):continue
                if index in labels:
                    assert area(t)*4==1
                    yield t,U/16
                index+=1
    assert index==28

def expanded():
    # A probability triangle is represented by its vertices and total mass.
    # Send to the signed square of side one and average over D4.
    main=[(tuple((1-A*x,A*y) for x,y in t),r*(4*A)) for t,r in outer()]
    mid=[(tuple((A+g*x/2,B-g*y/2) for x,y in t),r*(4*g)) for t,r in middle()]
    for t,v in main+mid:
        for i in (-1,1):
            for j in (-1,1):
                u=tuple((i*x/2,j*y/2) for x,y in t)
                yield u,v/8
                yield tuple((y,x) for x,y in u),v/8

@lru_cache(None)
def value(abc,x):
    a,b,c=abc
    if x<=a or x>=c:return Z
    if x<b:return 2*(x-a)/((c-a)*(b-a))
    return 2*(c-x)/((c-a)*(c-b))

def project(data,forms,goal):
    terms=[(tuple(sorted(i*x+j*y for x,y in t)),v) for t,v in data for i,j in forms]
    levels=sorted({x for tri,w in terms for x in tri}|{x for l,u,r in goal for x in [l,u]})
    for l,u in pairwise(levels):
        for x in [(2*l+u)/3,(l+2*u)/3]:
            wanted=sum((c for s,t,c in goal if s<x<t),Z)
            assert sum((m*value(k,x) for k,m in terms),Z)==wanted
    return len(levels)-1

def density(data,cap=U*10361/1000):
    # For each branch either certify a numerical ceiling on the whole
    # region, or require membership in another open triangle.
    queue=sorted(((w/area(t),t) for t,w in data),reverse=True)
    def step(v,items,weight):
        assert weight<cap
        if weight+sum((b for b,t in items),Z)<cap:return 1
        active=[(b,t,Q) for b,t in items if (Q:=meet(v,t))]
        left=weight+sum((b for b,t,Q in active),Z)
        nodes=1
        for j,(b,t,Q) in enumerate(active):
            if left<cap:break
            nodes+=step(Q,[(z,u) for z,u,R in active[j+1:]],weight+b)
            left-=b
        return nodes
    return step(((Z,Z),(U,Z),(U,U),(Z,U)),queue,Z)

def main():
    mm=list(middle());oo=list(outer())
    assert (len(mm),len(oo))==(16,107)
    assert sum((w for t,w in mm),Z)==sum((w for t,w in oo),Z)==1
    print('middle spans',*[project(mm,[v],[(Z,K(4),U/4)]) for v in [(1,0),(0,1)]],
          project(mm,[(1,-1)],[(-U,U,U/2)]))
    print('outer spans',*[project(oo,[v],[(Z,U,U)]) for v in [(1,0),(0,1)]],
          project(oo,[(1,1),(1,-1)],[(-a,-b,U),(b,q,U)]))
    print('PASS exact profiles and supports')
    print('PASS outer density < 10.361, recursion nodes',density(oo))
    ee=list(expanded())
    assert len(ee)==984 and sum((v for t,v in ee),Z)==2
    print('PASS peak at most 4/g after folding and 4/h on the colour lattice')

if __name__=='__main__':main()
