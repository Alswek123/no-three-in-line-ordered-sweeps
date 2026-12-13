"""Overlap penalty for two parts of a sweep. See overlap.md for the argument."""
from fractions import Fraction as Q
from math import isqrt, lcm
from pathlib import Path
import sys
from ceiling import power, projection, bernstein, refine, up

def require(ok):
    if not ok: raise ValueError("inequality or input check failed")

def ceil(n,d):
    return -(-n//d)

def scaled_up(x,Z):
    return ceil(x.numerator*Z,x.denominator)

def penalty(rows,S,depth,r,c,lam):
    Z=10**10
    J=len(rows)
    total=0
    k=3*(r-1)/4
    require(k>=0 and (k*Z).denominator==1)
    P=int((1+k)*Z)
    for i,row in enumerate(rows,1):
        e=i*i+(2*J-i)**2
        ell=Q(isqrt((2*J*Z)**2//e)+1,Z)
        q=scaled_up(k*lam*ell/c,Z)
        b,d=bernstein(row,S)
        d <<= (len(row)-1)*depth
        for block in refine(b,depth):
            for v in block:
                G=max(0,ceil(v*Z,d))
                # At a stationary maximum, 3g*y+q*y^2-p*y^3 = 2g*y+q*y^2/3.
                y0=isqrt(G*Z)+1
                y1=ceil(q*Z+isqrt((q*q+9*P*G)*Z*Z)+1,3*P)
                total+=max(6*G*Z*y0,(6*G*Z+q*y1)*y1)
    return up(Q(total,3*Z**3*(2*J)*(1<<depth)*len(rows[0])))

def check(path, depth=8, steps=80):
    a,b=Q(89,100),Q(95,100)
    r=Q(131,100)
    h,c,lam=Q(71,100),Q(214,100),Q(211,100)
    eta=Q(6,1000)
    alpha,beta=Q(399,1000),Q(5175,10000)
    pi_up=Q(355,113)
    raw=list(map(int,Path(path).read_bytes().split()))
    d,J,S,_=raw[:4]
    require(min(d,J,S)>0 and len(raw)==4+J*(d+1))
    rows=[power(raw[i:i+d+1]) for i in range(4,len(raw),d+1)]
    q,error=projection(rows,S)
    G=penalty(rows,S,depth,r,c,lam)
    U=12*c**2
    V=3*r*(r-1)*lam*a*b
    H=3*r**2*(r-1)*a*a*b/pi_up
    L=(V/(2*h**3)+H/h**4)/U
    print("penalty integral <=",G*10**12//1,"/ 10^12")
    print("mixed error <=",up(error)*10**12//1,"/ 10^12")
    # Make arrays of lower bounds for the Bernstein coefficients of
    # q - L (x^2/4 - eta x)/a - alpha, and slopes in t, likewise for C.
    # Round each coefficient DOWN. The parameter t is nonnegative.
    unit=10**12
    def controls(coeff):
        den=lcm(*(v.denominator for v in coeff))
        entries,z=bernstein([int(v*den) for v in coeff],den)
        divisor=z << ((len(coeff)-1)*depth)
        return [u*unit//divisor for section in refine(entries,depth) for u in section]
    tests=[]
    for sign in (-1,1):
        def make(mass,weight,offset,which):
            const=[weight*v for v in q]
            const[0]-=offset
            const[1]+=sign*L*eta/mass
            const[2]-=L/(4*mass)
            slope=[Q(0)]*len(q)
            slope[1]=sign*which*L/mass
            return controls(const),controls(slope)
        B,dB=make(a,1,alpha,-1)
        C,dC=make(b,r,beta,1)
        tests.extend(zip(B,dB,C,dC))
    vals=[]
    z=2*steps
    for j in range(steps+1):
        t=Q(j,z)
        s=sum(min(0,z*B+j*dB,z*C+j*dC) for B,dB,C,dC in tests)
        val=a*alpha+b*beta+Q(2*s,unit*z*len(tests))+2*L*(t*t-eta*eta)
        vals.append(val)
    # The lower envelope of affine functions is concave between nodes.
    marginal=min(vals)-L/(2*z*z)

    lower=2*marginal-(a+r*b)*error
    gap=U*lower-4*c**3*G+3*V/(2*h)+2*H/h**2-pi_up**2*(a+r**3*b)
    print("least node index",vals.index(min(vals)),"out of",steps)
    print("one marginal >=",marginal*unit//1,"/ 10^12")
    print("W-LD >=",lower*unit//1,"/ 10^12")
    print("gap >=",gap*unit//1,"/ 10^12")
    require(gap>0)
    print("PASS continuous ordered mass < 46/25")

if __name__=="__main__":check(sys.argv[1])
