"""Check all rational cutoffs for the height-dependent prefix estimate.
Python >= 3.10. Floats only in the optional display. See proof.md.
"""
from fractions import Fraction as F
from math import isqrt, lcm
from pathlib import Path
from ceiling import power, bernstein, refine, convex_integral, up
from tight import projection

def require(ok, what):
    if not ok:
        raise ArithmeticError(what)

def sqrt_up(t, unit=10**14):
    return F(isqrt(t.numerator*unit**2//t.denominator)+1,unit)

def tree():
    # On a face with b saturated entries, one large free entry,
    # and n-1-b equal free entries, enclose sum(s_i^(.75)) and sum(s_i^1.5).
    small=((2,F(109,100)),(3,F(1042,1000)),(5,F(1018,1000)),(7,F(101,100)))
    for p,goal in small:
        n=p*p+1
        K=(p+1)*goal
        D=131072
        # ceil(D^3*(i/D)^(3/4)) with integer fourth root
        v=[isqrt(isqrt(i**3*D**9))+1 for i in range(D//2+1)]
        worst=0
        for b in (0,1):
            m=n-b-1
            for i in range(D//2):
                # actual maximum free entry is in [i/D,(i+1)/D].
                if (i+1)*(m+1)<(D-b*D//2): continue
                j=min(D//2,(D-b*D//2-i+m-1)//m)
                x,y,z=v[D//2],v[i+1],v[j]
                u=b*x+y+m*z
                w=b*x*x+y*y+m*z*z
                worst=max(worst,K.denominator*u*u+(K.numerator-K.denominator)*w)
        # Two 1/2 entries and the rest zero need not be checked at a maximum.
        gap=K-F(worst,K.denominator*D**6)
        require(gap>0,("simplex",p,gap))
        print("simplex p =",p,"gap >",int(10**6*gap)-1,"/ 10^6")
    L=F(1)
    for p,goal in small:
        L*=goal
    for p in range(11,101):
        if all(p%j for j in range(2,isqrt(p)+1)):
            L*=(1+sqrt_up(F(p*p+1)))/(p+1)
    L*=F(200,199)
    print("tree product <=",up(L))
    require(L<F(119,100),"tree product")

def dual():
    path=Path(__file__).with_name("u32.dat")
    raw=list(map(int,path.read_bytes().split()))
    d,J,S,z=raw[:4]
    require((d,J,S,z)==(32,320,10**16,3983753546458099)
            and len(raw)==4+J*(d+1),"data")
    rows=[power(raw[i:i+d+1]) for i in range(4,len(raw),d+1)]
    q,error=projection(rows,S)
    r=[-x for x in q]
    r[0]+=F(z,S)
    den=lcm(*(a.denominator for a in r))
    H=up(convex_integral([int(a*den) for a in r],den,8,False))
    total=0
    gmax=0
    depth=8
    for j,row in enumerate(rows):
        terms,scale=bernstein(row,S)
        scale <<= (len(row)-1)*depth
        hi=0
        for block in refine(terms,depth):
            hi=max(hi,max(block))
            for k in block:
                if k>0:
                    total+=k*(1+isqrt(k*10**24//scale))
        # 1/ell^2 = s^2+(1-s)^2, decreasing on [0,1/2].
        gmax=max(gmax,F(hi*(j*j+(2*J-j)**2),scale*(2*J)**2))
    G=up(F(total,scale*10**12*len(rows[0])*(1<<depth)*2*J))
    print("E H G max(g/ell^2) <=",up(error),H,G,up(gmax),flush=True)
    require(error<=F(1,10**12) and H<=F(41374155293,10**12) and
            G<=F(708097118847,10**12) and gmax<=F(1171,1000)**2,"dual")

def finish():
    c=F(1867,1000)
    z=F(3983753546458099,10**16)
    E,H,G=F(1,10**12),F(41374155293,10**12),F(708097118847,10**12)
    P=F(355,113)**2
    D=12*c*c*(2*z-E)-P
    U=48*c*c*H+8*c**3*G
    # pi > 3.14159, sqrt(pi)>1.77245; the latter is checked below.
    root=F(177245,100000)
    require(root**2<F(314159,100000),"sqrt(pi)")
    lam=F(9,8)*c*F(1171,1000)
    a=F(9,16)
    B=lam*16/(3*root)*F(119,100)*a*F(3,4)
    delta=P*a-B
    print("upper intercept <=",up(U/D))
    print("coefficient >=",int(10**12*delta/D),"/ 10^12")
    require(D>0 and U/D<F(186671,100000) and delta/D>F(78,1000),"result")
    require(F(186671,100000)-F(78,8000)<F(1857,1000),"height 8")
    print("PASS ordered mass < 1.86671 - 0.078/C for C >= 1")

if __name__=="__main__":
    tree()
    finish()
    dual()
    print("PASS all arithmetic checks")
