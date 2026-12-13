"""Cross-check the overlap bound by shifted chords and the cubic maximum formula."""
from math import isqrt,comb,lcm
from fractions import Fraction as F
import second,sys

def integrate(coeffs,scale,N):
    J=len(coeffs)
    Z=10**9
    total=0
    k=93*Z//400
    for j,row in enumerate(coeffs,1):
        # q = (93/400)(211/214) / sqrt((1-s)^2+s^2)
        v=(2*J-j)**2+j*j
        q=isqrt((k*211*2*J)**2//(214**2*v))+1
        p=Z+k
        powers=second.cheby(row)
        curv=sum(abs(x)*(2*i)**4 for i,x in enumerate(row))
        deg=2*(len(powers)-1)
        den=scale*N**deg*8
        poly=[8*c*N**(deg-2*i) for i,c in enumerate(powers)]
        poly[0]+=curv*N**(deg-2)
        for i in range(N+1):
            t=0
            for v in reversed(poly):
                t=t*i*i+v
            g=max(0,-(-t*Z//den))
            D=q*q+9*g*p
            # The two upper values are in units of 1/Z.
            pure=2*g*(isqrt(g*Z)+1)//Z+1
            other=(2*q**3+27*g*p*q+2*D*(isqrt(D)+1))//(27*p*p)+1
            total+=(1 if i==0 or i==N else 2)*max(pure,other)
    return F(total,Z*4*J*N)

def check(filename,N=8192,K=64):

    with open(filename) as fh:
        d,J,scale,z=map(int,fh.readline().split())
        rows=[list(map(int,l.split())) for l in fh if l.strip()]
    e,q=second.project(list(map(second.cheby,rows)),scale)
    if e>F(15,10**9):raise ArithmeticError("mixed terms")
    den=lcm(*(c.denominator for c in q))
    p=[int(x*den) for x in q]
    H=sum(abs(sum(F(2*p[k]*comb(2*k,k-i),4**k) for k in range(i,d+1)))*(2*i)**4
          for i in range(1,d+1))
    a,b,r=F(89,100),F(95,100),F(131,100)
    h,c,lam,P=F(71,100),F(107,50),F(211,100),F(355,113)
    G=integrate(rows,scale,N)
    print("penalty integral <=",G)
    slope=12*c*c
    V=3*r*(r-1)*lam*a*b
    Q=3*r*r*(r-1)*a*a*b/P
    L=(V*h/2+Q)/(h**4*slope)
    U=10**13
    def fl(x):return U*x//1
    tden=2*K
    terms=[]
    for j in range(-N,N+1):
        x=F(j,N)
        y=sum(c*x**(2*i) for i,c in enumerate(q))-H/(den*8*N*N)
        T=F(2*j*j,8*N*N)-x*F(3,500)
        f=y-L*T/a-F(399,1000)
        g=r*y-L*T/b-F(207,400)
        terms.append((1 if abs(j)==N else 2,fl(f),fl(g),fl(-L*x/a),fl(L*x/b)))
    z=[]
    for i in range(K+1):
        v=sum(weight*min(0,tden*f+i*p,tden*g+i*q)
              for weight,f,g,p,q in terms)
        t=F(i,tden)
        z.append(F(v,2*N*U*tden)+a*F(399,1000)+b*F(207,400)+2*L*(t*t-F(9,250000)))
    result=2*min(z)-L/(tden*tden)-e*(a+b*r)
    gap=slope*result-4*c**3*G+3*V/(2*h)+2*Q/h**2-P**2*(a+b*r**3)
    print("W-LD >=",fl(result),"/ 10^13")
    print("gap >=",fl(gap),"/ 10^13")
    if gap<=0:raise ArithmeticError()
    print("PASS trapezoid check of overlap inequality")
if __name__=='__main__':check(sys.argv[1])
