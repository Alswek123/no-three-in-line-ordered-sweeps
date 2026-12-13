"""Exact checks for the lifted hyperbola note. No third-party dependencies."""
from math import gcd, lcm
from itertools import combinations
from fractions import Fraction as F
from pathlib import Path

def read(name):
    return list(map(int,Path(__file__).with_name(name).read_bytes().split()))
def require(ok,why):
    if not ok: raise ValueError(why)
def show(x):
    return f"{x} (about {float(x):.10f})"

def lower(n):
    D=10**8
    h=read(f'trial{n}_5.dat')
    require(len(h)==n*(n+1)//2 and min(h)>=0,"density")
    a=list(range(n-1,-1,-1))+list(range(n))
    def weight(i,j):
        if i<j: i,j=j,i
        return h[i*(i+1)//2+j]
    table=[[weight(i,j) for j in a] for i in a]
    m=sum(map(sum,table))
    H=-(-max(h)//D)
    print("mass",show(F(m,4*n*n*D)),"height ceiling",H)
    require(H<=32,"height")
    require(max(map(sum,table))<=4*n*D,"axis")
    rows=[(i,j,v) for i,row in enumerate(table) for j,v in enumerate(row) if v]
    high=F()
    total=0
    for u in range(1,H):
        for v in range(1,u+1):
            if gcd(u,v)>1: continue
            hist=[0]*((2*n+1)*(u+v))
            for i,j,t in rows:
                hist[i*u+j*v]+=t
            ker=[min(z,u+v-z,v) for z in range(u+v+1)]
            peak=max(sum(k*hist[x-z] for z,k in enumerate(ker)) for x in range((u+v)*2*n+1))
            # Negative indices in this sum lie inside the padded zero tail.
            val=F(peak,2*n*D*u*v)
            if u>=4:high=max(high,val)
            if val>1 or u<=3:print("normal",u,v,show(val))
            require(val<=1,("normal",u,v,val))
            total+=1
    print("nonaxial types checked",total,"maximum for heights 4 to H-1",show(high))
    return F(m,4*n*n*D)

def upper(n):
    N,m,D,*h=read(f'dual3_{n}.txt')
    require((N,m)==(n,3) and D>0 and len(h)==6*n+3 and min(h)>=0,"dual")
    dirs=[(1,0),(0,1),(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)]
    # A vertex consists of the intersection of two nonparallel integer level lines.
    # Use Cramer's rule to list all fractional offsets modulo 1.
    L=lcm(*(abs(a*d-b*c) for (a,b),(c,d) in combinations(dirs,2)))
    offsets=set()
    for (a,b),(c,d) in combinations(dirs,2):
        det=a*d-b*c
        for u in range(abs(det)):
            for v in range(abs(det)):
                offsets.add((((d*u-b*v)*(L//det))%L,((a*v-c*u)*(L//det))%L))
    rows=[h[:n+1],h[n+1:3*n+2],h[3*n+2:]]
    def interpolate(row):
        return [(L-r)*a+r*b for a,b in zip(row,row[1:]) for r in range(L)]+[L*row[-1]]
    A,B,C=map(interpolate,rows)
    best=None;count=0
    for i,j in offsets:
        for x in range(i,L*n+1,L):
            for y in range(j,x+1,L):
                value=A[x]+A[y]+B[x+y]+B[x-y]+C[2*x+y]+C[2*x-y]+C[x+2*y]+C[abs(x-2*y)]
                if best is None or value<best:best=value
                count+=1
    require(best>=L*D,("dual shortfall",best,L*D))
    cost=F(sum(k*(2*sum(r)-r[0]-r[-1]) for k,r in zip((4,2,4),rows)),2*n*D)
    print("cover vertices",count,"minimum",show(F(best,L*D)),"cost",show(cost))
    return cost

def bounded(name):
    n,D,*h=read(name)
    require(D>0 and n>0 and len(h)==3*n+2 and min(h)>=0,"bounded cover")
    A=h[:n+1];B=h[n+1:]
    base=F(2*(2*sum(A)-A[0]-A[-1])+(2*sum(B)-B[0]-B[-1]),n*D)
    def residual(x,y):
        # x,y doubled, of the same parity.
        return max(0,2*D-A[x//2]-A[(x+1)//2]-A[y//2]-A[(y+1)//2]
                   -2*B[(x+y)//2]-2*B[abs(x-y)//2])
    # Each square has four triangles sharing a center. Corners occur twice.
    w=0
    for i in range(n):
        for j in range(n):
            w+=4*residual(2*i+1,2*j+1)
            w+=2*sum(residual(2*i+s,2*j+t) for s in (0,2) for t in (0,2))
    fee=F(w,24*n*n*D)
    print(name,show(base),"+ alpha *",show(fee))
    return base,fee

if __name__=='__main__':
    a=lower(144)
    b=upper(144)
    require(F(157652,100000)<a<b<F(157659,100000),"bracket")
    base,fee=bounded('cover96_3315.txt')
    require(base+F(3314,1000)*fee<F(1568,1000),"bounded cover")
    print("PASS projection estimates")
