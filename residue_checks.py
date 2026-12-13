"""Finite identities used in periodic.md. Diagnostics, not a proof of the limits."""
from fractions import Fraction as Q
from math import gcd
from itertools import product
from collections import defaultdict

def require(test):
    if not test: raise ArithmeticError()

def normals(q):
    R=list(product(range(q),repeat=2))
    W=[(a,b) for a,b in R if gcd(a,b,q)==1]
    count=defaultdict(int)
    for a,b in W:
        freq={(k*a%q,k*b%q) for k in range(q)}
        require(len(freq)==q)
        for pair in freq:count[pair]+=1
    for x,y in R:
        d=q//gcd(x,y,q)
        phi=sum(gcd(i,d)==1 for i in range(d))
        omega=sum(gcd(i,j,d)==1 for i,j in product(range(d),repeat=2))
        require(Q(count[x,y],len(W))==Q(phi,omega))

def pair(a,b):
    x,y=a[0]-b[0],a[1]-b[1]
    h=gcd(x,y)
    if y<0 or (y==0 and x<0):x,y=-x,-y
    return (x//h,y//h)

def repeated(n):
    points=list(product(range(n),repeat=2))
    h=[1+(i*7+j*5+i*j)%13 for i,j in points]
    # A non-lexicographic order.
    order=sorted(range(n*n),key=lambda i:i*193%271)
    lines=defaultdict(set)
    earlier=0
    for t,i in enumerate(order):
        seen=defaultdict(int)
        x,y=points[i]
        for j in order[:t]:
            v=pair(points[i],points[j])
            lines[v,x*v[1]-y*v[0]].update([i,j])
            earlier+=h[i]*h[j]*seen[v]
            seen[v]+=h[j]
    cube=0
    for indices in lines.values():
        a=sum(h[i] for i in indices)
        b=sum(h[i]**2 for i in indices)
        c=sum(h[i]**3 for i in indices)
        cube+=a**3-3*a*b+2*c
    require(cube==6*earlier)

def parity():
    # Height two in even columns, zero in odd columns.
    h={(a,b):2*(1-a) for a,b in product(range(2),repeat=2)}
    A=[]
    for w in [(1,0),(0,1),(1,1)]:
        for z in range(2):
            A.append(Q(sum(v for r,v in h.items() if (r[0]*w[0]+r[1]*w[1])%2==z),2))
    require(sum(A)==6 and sum(t**3 for t in A)==12)

if __name__=='__main__':
    for q in range(1,33):normals(q)
    for n in range(2,14):repeated(n)
    parity()
    print('PASS finite Fourier counts, triple identities and parity example')
