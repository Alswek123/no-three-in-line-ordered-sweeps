"""Check a density for the order-independent cubic relaxation only."""
import sys
from pathlib import Path
from fractions import Fraction as Q

def upper_log(a,b):
    # Enclose log(b/a), 0 < a < b, by the odd power series.
    w=(b-a)/(b+a)
    z=w*w
    h=24
    total=2*sum(w**(2*i+1)/(2*i+1) for i in range(h))
    err=2*w**(2*h+1)/((2*h+1)*(1-z))
    return total,total+err

def cubic_band(corners,a,b):
    # Integral over intercepts of the cube of the scaled chord mass.
    # The mediant fixes the ordering of intercepts throughout the open band.
    p=a.numerator+b.numerator
    q=a.denominator+b.denominator
    knots=sorted(corners,key=lambda z:q*z[1]-p*z[0])
    # Intercepts are y-m*x. The scaled mass at knot i is u+v*m.
    coeff=[0]*5
    s=u=v=0
    for (x,y,h),(xx,yy,_) in zip(knots,knots[1:]):
        s+=h
        c=yy-y
        d=x-xx
        U=u+s*c
        V=v+s*d
        # Four times the integrated cube of the linear interpolant
        # over the interval between adjacent intercepts.
        l=u+U
        m=v+V
        x0=u*u+U*U
        x1=2*(u*v+U*V)
        x2=v*v+V*V
        e=c*l
        f=c*m+d*l
        g=d*m
        coeff[0]+=e*x0
        coeff[1]+=e*x1+f*x0
        coeff[2]+=e*x2+f*x1+g*x0
        coeff[3]+=f*x2+g*x1
        coeff[4]+=g*x2
        u,v=U,V
    if u or v or s+knots[-1][2]:
        raise ArithmeticError("unclosed chord")
    ans=coeff[3]*(b-a)+coeff[4]*(b*b-a*a)/2
    if a:
        ans+=coeff[0]*(1/(a*a)-1/(b*b))/2 + coeff[1]*(1/a-1/b)
        lo,hi=upper_log(a,b)
        ans+=coeff[2]*(hi if coeff[2]>0 else lo)
    elif any(coeff[:3]):
        raise ArithmeticError("singular band")
    return ans

def check(path):
    with open(path) as f:
        k=int(f.readline())
        h=[list(map(int,line.split())) for line in f if line.strip()]
    if k<=0 or len(h)!=k or any(len(row)!=k for row in h):
        raise ValueError("dimensions")
    scale=10**6
    W=[[0]*(k+1) for _ in range(k+1)]
    for i in range(k):
        for j in range(k):
            v=h[i][j]
            if v<0 or v!=h[j][i] or v!=h[k-1-i][j]:
                raise ValueError("positivity or square symmetry")
            W[i+1][j]+=v
            W[i][j+1]+=v
            W[i][j]-=v
            W[i+1][j+1]-=v
    M=Q(sum(map(sum,h)),scale*k*k)
    rows=max(map(sum,h))
    diag=max(sum(h[i][i+l] for i in range(k-l)) for l in range(k))
    cap=max(Q(rows,k*scale),Q(diag,k*scale),Q(max(map(max,h)),2*scale))
    print("mass",M,"line load <=",cap)
    if cap>=2:raise ValueError("line capacity")
    corners=[(i,j,W[i][j]) for i in range(k+1) for j in range(k+1) if W[i][j]]
    slopes=sorted({Q(i,j) for j in range(1,k+1) for i in range(j+1)})
    # The four equivalent slope charts cancel the factor four above.
    unit=10**14
    total=0
    for a,b in zip(slopes,slopes[1:]):
        out=cubic_band(corners,a,b)/(scale**3*k**4)
        total+=-(-out*unit//1)
    energy=Q(total,unit)
    gap=Q(3141592,10**6)**2*M-energy
    print("bands",len(slopes)-1,"cubic integral <=",energy)
    print("gap >",gap*unit//1-1,"/ 10^14")
    if M<=Q(1866,1000) or gap<=0:raise ValueError("insufficient separation")
    print("PASS cubic relaxation mass > 1.866")
    return M,cap,energy

if __name__=="__main__":check(sys.argv[1])
