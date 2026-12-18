"""Outward integer bounds on every remaining lattice projection."""
from collections import defaultdict
from math import gcd
from field import K,g
from witness import expanded

# Isolate w by the signs of its strictly increasing defining polynomial.
N=10**24
def poly(x):
    return x**3-24*x*N**2+14*N**3

# Find the bracketing lattice integers without any floating point step.
lo,hi=4*N,5*N
while hi-lo>1:
    z=(lo+hi)//2
    if poly(z)<0:lo=z
    else:hi=z
assert poly(lo)<0<poly(hi)
D=10**12

def up(z):
    # Return an upper estimate in units 1/D, also when z is negative.
    a,b,c,d=z.parts()
    v=a*N*N + b*N*(hi if b>0 else lo)+c*(hi if c>0 else lo)**2
    return -((-D*v)//(d*N*N))

def maximum(data,i,j):
    # Shift every projected coordinate by i, so slopes rounded up
    # multiply only nonnegative coordinates.
    events=defaultdict(lambda:[0,0])
    def add(l,h,a,b):
        u,v=up(a),up(b)
        events[l][0]+=u;events[l][1]+=v
        events[h][0]-=u;events[h][1]-=v
    for tri,m in data:
        l,r,h=sorted(i*x+j*y+i for x,y in tri)
        assert 0<=l<h<=2*i
        p=2*m/(h-l)
        if l<r:
            a=p/(r-l)
            add(l,r,a,-a*l)
        if r<h:
            a=p/(r-h)
            add(r,h,a,-a*h)
    left=None;peak=A=B=0
    for t in sorted(events):
        if left is not None:
            x=up(t) if A>=0 else -up(-left)
            peak=max(peak,A*x+B*D)
        a,b=events[t]
        A+=a;B+=b
        left=t
    assert A==B==0
    return -((-peak)//D),len(events)-1

def main():
    assert 4/g<50
    data=list(expanded())
    top=0;worst=[];cnt=0
    for i in range(2,25):
        for j in range(1,i):
            if gcd(i,j)>1:continue
            val,n=maximum(data,i,j)
            assert val*1000<1809*D,(i,j,val)
            if val>top:top=val;worst=[]
            if val==top:worst.append((i,j))
            cnt+=1
            print(i,j,n,val)
    assert top<2*D
    print('PASS',cnt,'slopes. Maximum upper numerator',top,'over',D,'at',worst)
    print('PASS all heights from 25 by the density bound')

if __name__=='__main__':main()
