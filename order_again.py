"""Trapezoid cross-check for ordered.md, using second.py."""
import sys
from fractions import Fraction as F
from math import comb, lcm
import second

def check(filename,N=8192,K=64):
    if second.check(filename)>F(70803,10**5):raise ArithmeticError("cost")
    with open(filename) as fh:
        d,J,scale,z=map(int,fh.readline().split())
        rows=[list(map(int,l.split())) for l in fh if l.strip()]
    e,q=second.project(list(map(second.cheby,rows)),scale)
    if e>F(15,10**9):raise ArithmeticError("mixed terms")
    den=lcm(*(c.denominator for c in q))
    p=[int(x*den) for x in q]
    H=sum(abs(sum(F(2*p[k]*comb(2*k,k-i),4**k) for k in range(i,d+1)))*(2*i)**4
          for i in range(1,d+1))
    a,b,r=F(4,5),F(53,50),F(113,100)
    h,w,G,P=F(69,100),F(1409,1000),F(70803,10**5),F(355,113)
    slope=12*w*w/G**2
    K1=3*a*b*((a+b)*r**3-a*r-b*r**2)/P
    L=K1/(h**4*slope)
    U=10**13
    def fl(x):return U*x//1
    tden=2*K
    terms=[]
    for j in range(-N,N+1):
        x=F(j,N)
        y=sum(c*x**(2*i) for i,c in enumerate(q))-H/(den*8*N*N)
        T=F(2*j*j,8*N*N)-x/40
        f=y-L*T/a-F(1991,5000)
        g=r*y-L*T/b-F(1123,2500)
        terms.append((1 if abs(j)==N else 2,fl(f),fl(g),fl(-L*x/a),fl(L*x/b)))
    z=[]
    for i in range(K+1):
        v=sum(weight*min(0,tden*f+i*p,tden*g+i*q)
              for weight,f,g,p,q in terms)
        t=F(i,tden)
        z.append(F(v,2*N*U*tden)+a*F(1991,5000)+b*F(1123,2500)+2*L*(t*t-F(1,1600)))
    result=2*min(z)-L/(tden*tden)-e*(a+b*r)
    gap=slope*result-8*w**3/G**2+2*K1/h**2-P**2*(a+b*r**3)
    print("W-LD >=",fl(result),"/ 10^13")
    print("gap >=",fl(gap),"/ 10^13")
    if result<F(139268,100000) or gap<=0:raise ArithmeticError()
    print("PASS trapezoid check of ordered inequality")
if __name__=='__main__':check(sys.argv[1])
