"""Order-sensitive ceiling for continuous mass sweeps. Read ordered.md."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
from ceiling import power, projection, bernstein, refine, convex_integral, up
import sys

def check(path, depth=8, steps=50):
    r=Q(113,100)
    a,b=Q(4,5),Q(53,50)
    J0=Q(1409,1000)
    h=Q(69,100)
    eta=Q(1,40)
    alpha,beta=Q(3982,10000),Q(4492,10000)
    pi_up=Q(355,113)
    G0=Q(70803,100000)
    raw=list(map(int,Path(path).read_bytes().split()))
    d,J,S,_=raw[:4]
    if min(d,J,S)<1 or len(raw)!=4+J*(d+1):
        raise ValueError("dimensions")
    rows=[power(raw[i:i+d+1]) for i in range(4,len(raw),d+1)]
    q,error=projection(rows,S)
    G=up(sum(convex_integral(row,S,depth,True) for row in rows)/(2*J))
    if G>G0 or error>Q(15,10**9):
        raise ValueError("projection data")
    U=12*J0**2/G0**2
    V=3*a*b*(a*(r**3-r)+b*(r**3-r**2))/pi_up
    L=V/(h**4*U)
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
    lower=2*marginal-(a+r*b)*Q(15,10**9)
    target=Q(139268,100000)
    gap=U*target-8*J0**3/G0**2+2*V/h**2-pi_up**2*(a+r**3*b)
    print("least node index",vals.index(min(vals)),"out of",steps)
    print("one marginal >=",marginal*unit//1,"/ 10^12")
    print("W-LD >=",lower*unit//1,"/ 10^12")
    print("gap >=",gap*unit//1,"/ 10^12")
    if lower<target or gap<=0:
        raise ValueError("insufficient separation")
    print("PASS continuum ordered mass < 93/50")

if __name__=="__main__":check(sys.argv[1])
