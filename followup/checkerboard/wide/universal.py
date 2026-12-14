"""Directed integer bounds on every extra projection of the new mixture."""
from pathlib import Path
from math import gcd,isqrt
from itertools import product, permutations
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'exact'))
from algebra import K
from check import p,m,h,constants,require
from slices import equations
Q=10**13
R=10**60

def root():
    a,b=4*R,5*R
    while b-a>1:
        c=(a+b)//2
        if c**3-24*c*R**2+14*R**3<0:
            a=c
        else:
            b=c
    return a,b
W0,W1=root()

def box(z):
    x,y,v,d=z.parts()
    l=x*R**2+min(y*W0,y*W1)*R+min(v*W0**2,v*W1**2)
    u=x*R**2+max(y*W0,y*W1)*R+max(v*W0**2,v*W1**2)
    return Q*l//(d*R**2), -((-Q*u)//(d*R**2))

def ceil(x,y):
    if y<=0: raise ValueError('positive denominator required')
    return -((-x)//y)

def lin(u,X,v,Y,d):
    x,U=X
    y,V=Y
    return (min(u*x,u*U)+min(v*y,v*V))//d,ceil(max(u*x,u*U)+max(v*y,v*V),d)

def rows():
    result=[]
    triangles=[]
    masses=[]
    for line in Path(__file__).with_name('wide.txt').read_text().splitlines():
        vals=list(map(int,line.split()))
        require(len(vals)==28 and all(x>0 for x in vals[3::4]),'integer format')
        z=[K(*vals[j:j+4]) for j in range(0,28,4)]
        v=[(z[i],z[i+1]) for i in (1,3,5)]
        (x0,y0),(x1,y1),(x2,y2)=v
        require(z[0]>0 and (x1-x0)*(y2-y0)!=(x2-x0)*(y1-y0),'positive nondegenerate')
        require(all(0<=x<=1 and 0<=y<=1 for x,y in v),'unit square')
        triangles.append(v)
        masses.append(z[0])
        pts=[(box(1-p-m*z[i]),box(m*z[i+1])) for i in (1,3,5)]
        result.append((box(3*m*z[0]/2)[1],pts))
    require(len(masses)==133 and sum(masses)==1,'total mass')
    count=0
    for row,goal in equations(triangles):
        count+=1
        require(sum(u*v for u,v in zip(row,masses))==goal,('projection',count))
    print('PASS',len(masses),'triangles and',count,'exact slice identities')
    return result

def orientations(a,b):
    for i,j in product((1,-1),repeat=2):
        yield i*(a+b),j*(a-b)
        yield i*(a-b),j*(a+b)

def tail(data,N=64):
    # Normalize the larger coefficient to 1. Bound any triangle's projected
    # density by its numerator over the span of its three projected vertices.
    peak=0
    for k in range(N):
        events=[]
        for (u,v),(s,t) in zip(orientations(N,k),orientations(N,k+1)):
            for wt,pts in data:
                left=[lin(u,x,v,y,2*N) for x,y in pts]
                right=[lin(s,x,t,y,2*N) for x,y in pts]
                lo=[min(L[0],R[0]) for L,R in zip(left,right)]
                hi=[max(L[1],R[1]) for L,R in zip(left,right)]
                span=max(lo)-min(hi)
                val=ceil(wt*Q,span)
                events.append((min(lo),val))
                events.append((max(hi),-val))
        count=0
        for _,v in sorted(events,key=lambda item:(item[0],-item[1])):
            count+=v
            peak=max(count,peak)
    print('tail triangle peak (normalized)',peak,'/',Q,flush=True)
    if peak>11*Q:raise ArithmeticError(peak)

def terms(a,b,data):
    H=box(h)
    for u,v in orientations(a,b):
        # Sphere projection.
        k=4*(u*u+v*v)-7*u*v
        rootlo=isqrt(Q*Q*k)
        rad=ceil(H[1]*(rootlo+1),4*Q)
        x,y=box((1-p)*(u+v)/4)
        yield x-rad,y+rad,ceil(Q*Q,rootlo),None
        for wt,pts in data:
            z=[lin(u,x,v,y,2) for x,y in pts]
            lo=min(v[0] for v in z)
            hi=max(v[1] for v in z)
            span=max(v[0] for v in z)-min(v[1] for v in z)
            height=ceil(wt*Q,span)
            cases=[]
            for i,j,l in permutations(range(3)):
                (a0,a1),(b0,b1),(c0,c1)=z[i],z[j],z[l]
                if a0>b1 or b0>c1 or a0>c1: continue
                # Lower half and the reflected upper half.
                cases.append((a0,a1,b0,b1,c0,c1,(i,j,l).index(0),1))
                cases.append((-c1,-c0,-b1,-b0,-a1,-a0,(l,j,i).index(0),-1))
            if not cases: raise ArithmeticError('no possible ordering')
            yield lo,hi,height,cases

def estimate(i,j,cases):
    top=0
    for a,A,b,B,c,C,mark,sign in cases:
        lo,hi=(i,j) if sign==1 else (-j,-i)
        if lo>B or hi<a:continue
        if c<=A:return Q
        if b<=A:
            if mark!=2:return Q
            top=max(top,min(Q,ceil((hi-a)*Q,c-A)))
            continue
        U=min(Q,ceil((hi-a)*Q,b-A))
        if mark==0:
            x=max(0,(lo-A)*Q//(B-a))
            y=max(0,(lo-A)*Q//(C-a))
            factor=min(Q,ceil(U*(2*Q-x-y),Q))
        elif mark==1:
            factor=ceil(U*U,Q)
        else:
            V=min(Q,ceil((hi-a)*Q,c-A))
            factor=ceil(U*V,Q)
        top=max(top,factor)
    return top

def finite(a,b,data,box_radius=None):
    C=1+(a+b)%2
    cap=C*Q
    if box_radius is not None:
        cap=(cap*2*box_radius)//(2*box_radius+C*(a+b))
    stack=[(0,ceil((a+b)*Q,2),list(terms(a,b,data)))]
    peak=0;leaves=0
    while stack:
        i,j,vals=stack.pop()
        keep=[item for item in vals if item[0]<=j and item[1]>=i]
        bound=sum(t if s is None else ceil(t*estimate(i,j,s),Q) for _,_,t,s in keep)
        if bound<=cap:
            peak=max(peak,bound)
            leaves+=1
        else:
            z=(i+j)//2
            if z==i: raise ArithmeticError((a,b,i/Q,bound/Q,cap/Q))
            stack.extend([(i,z,keep),(z,j,keep)])
    return leaves,peak

if __name__=='__main__':
    constants()
    data=rows()
    tail(data)
    types=leaves=0
    for a in range(2,19):
        for b in range(1,a):
            if gcd(a,b)!=1 or a*(1+(a+b)%2)>=19:continue
            n,z=finite(a,b,data)
            types+=1;leaves+=n
            print('slope',a,b,n,z,flush=True)
    print('PASS',types,'directions,',leaves,'subintervals')
