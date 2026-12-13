"""Higher-degree cross-check using binomial tails and trapezoids."""
from math import comb, factorial, isqrt, lcm
from fractions import Fraction as F
import sys

def cheby(v):
    # Closed form for T_{2k}, retaining the even coefficients.
    p=[v[0]]+[0]*(len(v)-1)
    for k in range(1,len(v)):
        for i in range(k+1):
            c=k*(-1)**(k-i)*factorial(k+i-1)*4**i
            f=factorial(k-i)*factorial(2*i)
            if c % f: raise ArithmeticError()
            p[i]+=v[k]*(c//f)
    return p

def project(poly,units):
    jn=len(poly)
    d=len(poly[0])
    out=[[F(0) for i in range(d)] for j in range(d)]
    for k in range(d):
        r=2*k
        # The difference of two binomial tails integrates the Bernstein basis.
        def tail(i,j):
            return sum(comb(r+1,h)*j**h*(2*jn-j)**(r+1-h) for h in range(2*i+1,r+2))
        for i in range(k+1):
            w=sum(p[k]*(tail(i,j+1)-tail(i,j)) for j,p in enumerate(poly))
            out[i][k-i]=F(w,(r+1)*(2*jn)**(r+1)*units)
    # Bound the mixed terms after expanding consecutive variables in T_{2k}.
    def expand(p):
        return [sum(F(p[k]*comb(2*k,k-i)*(2-int(i==0)),4**k)
                    for k in range(i,d)) for i in range(d)]
    first=[expand([F(0)]+[(out[i][j]+out[j][i])/2 for j in range(1,d)])
           if i else [F(0)]*d for i in range(d)]
    e=sum(abs(x) for col in zip(*first) for x in expand(col))
    b=[(x[0]+y)/2 for x,y in zip(out,out[0])]
    b[0]/=2
    return e,b

def cap(p,den,K,K2,N,power):
    # For |p''| <= K/den, add K/(8 den N^2) to both endpoints.
    # Chord interpolation then dominates p throughout each subinterval.
    D=2*(len(p)-1)
    coeff=[a*N**(D-2*i) for i,a in enumerate(p)]
    bottom=den*N**D*8
    multiplier=N**(D-2)
    # Exact forward differences of the polynomial on this grid.
    values=[sum(c*i**(2*j) for j,c in enumerate(coeff)) for i in range(D+1)]
    diff=[]
    while values:
        diff.append(values[0])
        values=[b-a for a,b in zip(values,values[1:])]
    total=0
    for i in range(N+1):
        # Each endpoint must cover both adjacent intervals.
        divisor=N*N-(i+1)**2
        local=K if divisor<=0 else min(K,-(-(2*K2*N*N)//divisor))
        a=8*diff[0]+local*multiplier
        if a>0:
            v=a*(1+isqrt((a*10**24)//bottom)) if power else a
            total+=v*(1 if i in (0,N) else 2)
        for l in range(D):
            diff[l]+=diff[l+1]
    return F(total,2*N*bottom*(10**12 if power else 1))

def check(filename,N=32768):
    with open(filename) as f:
        d,J,scale,z=map(int,f.readline().split())
        cols=[list(map(int,row.split())) for row in f if row.strip()]
    if len(cols)!=J or any(len(row)!=d+1 for row in cols): raise ValueError()
    p=list(map(cheby,cols))
    delta,q=project(p,scale)
    r=[-x for x in q]
    r[0]+=F(z,scale)
    den=lcm(*(a.denominator for a in r))
    b=[int(a*den) for a in r]
    # Convert x^(2k) to cos(2i theta) by the binomial formula.
    curv=curv2=0
    for i in range(1,d+1):
        ck=sum(F(2*b[k]*comb(2*k,k-i),4**k) for k in range(i,d+1))
        curv+=abs(ck)*(2*i)**4
        curv2+=abs(ck)*(2*i)**2
    curv=-(-curv//1)
    H=cap(b,den,curv,-(-curv2//1),N,False)
    G=0
    for poly,row in zip(p,cols):
        curv=sum(abs(c)*(2*i)**4 for i,c in enumerate(row))
        curv2=sum(abs(c)*(2*i)**2 for i,c in enumerate(row))
        G+=cap(poly,scale,curv,curv2,N,True)/(2*J)
    # Slightly looser jointly sufficient rational cutoffs.
    tol=F(1,10**10)
    def ceil(v): return -(-v//tol)*tol
    a,b,c=[ceil(x) for x in (delta,H,G)]
    print("residual, penalty, cost",a,b,c)
    W=F(186671,100000)
    L=2*F(z,scale)-a-4*b/W
    if L<=0 or 4*W**2*L**3 <= (F(355,113)*c)**2:
        raise ValueError("insufficient separation")
    print("PASS alternate mass ceiling",W)
    return c

if __name__=='__main__':check(sys.argv[1])
