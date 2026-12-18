"""Upper bound for the other slopes using integer bins, without angles.py.

This check shares the actual triangles with witness.py. Once their entries
have been enclosed by integers, neither a field comparison nor an affine
slope computation in the field is used. The middle and outer data can be processed together.
"""
from collections import defaultdict
from math import gcd
from witness import expanded

P=10**30
L=4*P;R=5*P
def f(t):return t*(t*t-24*P*P)+14*P**3
while L+1<R:
    m=(L+R)//2
    if f(m)<0:L=m
    else:R=m
assert f(L)<0<f(R)
Q=10**27
B=2**32
V=10**28

def bound(z):
    a,b,c,d=z.parts()
    x=a*P**2
    y=b*P*L,b*P*R
    w=c*L*L,c*R*R
    return ((x+min(y)+min(w))*Q//(d*P**2),
            -((-(x+max(y)+max(w))*Q)//(d*P**2)))

def ceiling(u,v):
    assert v>0
    return -( (-u)//v )

def profile(T,i,j):
    marks=defaultdict(lambda:[0,0])
    def put(a,b,k,r):
        marks[a][0]+=k
        marks[a][1]+=r
        marks[b][0]-=k
        marks[b][1]-=r
    # Move all distinct projected knots to distinct integers by a
    # common increasing map. A jump at a knot must keep its side.
    pos={}
    def mark(z):
        key=z.parts()
        if key not in pos:
            a,b=bound(z)
            x=a*B//Q
            assert x*Q<=B*a<=B*b<(x+2)*Q
            pos[key]=x
        return pos[key]
    for t,M in T:
        u,v,w=sorted(mark(i*x+j*y) for x,y in t)
        peak=ceiling(2*M*V*B,Q*(w-u-2))
        if u<v:
            k=ceiling(peak,v-u-2)
            put(u,v,k,k*(3-u))
        if v<w:
            k=ceiling(peak,w-v-2)
            put(v,w,-k,k*(w+2))
    a=sorted(pos.values())
    assert all(x+2<y for x,y in zip(a,a[1:]))
    E=F=peak=0
    for x,(e,f0) in sorted(marks.items()):
        peak=max(peak,E*(x-1)+F)
        E+=e
        F+=f0
        peak=max(peak,E*x+F)
    assert E==F==0
    return peak

def main():
    assert __debug__
    T=[(t,bound(w)[1]) for t,w in expanded()]
    best=(0,0,0)
    n=0
    for i in range(2,25):
        for j in range(1,i):
            if gcd(i,j)>1:continue
            value=profile(T,i,j)
            assert value<2*V,(i,j,value)
            best=max(best,(value,i,j))
            n+=1
    assert n==179
    print('PASS interval bins',B,'directions',n,'ceiling',best[0],'over',V,'at',best[1:])
if __name__=='__main__':main()
