"""Bounds for a perturbation constructed directly from the knot offsets.
Arithmetic in Q(w), standard Python only.
"""
from waves import (K, G, L, E, m, h, c, gamma, omega, absval, cuts, dec, value,
                   fl, lm, weights, require, alpha, r, predicted)
from partition import grid, split, summary
from fractions import Fraction
from pathlib import Path

Z,U=K(),K(1)
half = U/2


class V(tuple):
    def __mul__(self, x):
        return V(t*x for t in self)

    def __add__(self,b):
        return V(t+u for t,u in zip(self,b,strict=True))

    def __neg__(self):
        return V(-t for t in self)

    def __sub__(self,b):
        return self+(-b)

    def dot(self,b):
        return sum(x*y for x,y in zip(self,b,strict=True))


def transpose(A):
    return [V(v) for v in zip(*A,strict=True)]


def product(A,B):
    t=transpose(B)
    return [V(a.dot(b) for b in t) for a in A]


def basis(n):
    return [V(U if i==j else Z for j in range(n)) for i in range(n)]


def inverse(A):
    n=len(A)
    M=[V(row+i) for row,i in zip(map(tuple,A),map(tuple,basis(n)))]
    for i in range(n):
        p=next(j for j in range(i,n) if M[j][i]!=0)
        M[p],M[i]=M[i],M[p]
        M[i]=M[i]*(1/M[i][i])
        for j in range(n):
            if j!=i:
                M[j]=M[j]-M[i]*M[j][i]
    B=[V(w[n:]) for w in M]
    require(product(A,B)==basis(n),'inverse')
    return B


def responses():
    k,l,a,u,d1,b1,d2,b2=basis(8)
    data=[]
    # Derivative of the right branch minus that of the left.
    for d,b,other in ((d1,b1,d2),(d2,b2,d1)):
        data.extend([(b-d,u,k),(-a*2-other-b,-l*2-u,-k),(a*2+other,l*2,k)])
    data.extend([(a,l,k*half),(-a-b1-b2,-u-l,-k*half),(a+b1+b2,u+l,k*half)])
    X=cuts[:3]+cuts
    J=weights[:3]+weights
    A=[p+q*x+r*(x*x) for (p,q,r),x in zip(data,X)]
    B=[q+r*(2*x) for (p,q,r),x in zip(data,X)]
    T=transpose(A)
    L0=product(inverse(product(T,A)),T)
    require(A[0]+A[1]==A[3]+A[4] and J[0]==J[1]==J[3]==J[4],'one relation')
    params=[V(p*w for p,w in zip(row,J)) for row in L0]
    return params,product(B,params)


def mag(row):
    # For m and M each pair lies in |u|,|v|<=3/4, |u|+|v|<=1.
    # On the remaining coordinates use [-1/2,1/2].
    b=sum(absval(x) for x in row)/2
    return b+sum(absval(absval(row[i])-absval(row[i+3])) for i in (0,1))/4


def control():
    params,slopes=responses()
    k,l,a,u,d1,b1,d2,b2=params
    Z1=K(31)/10
    Z2=K(11)/10
    Z3=K(4)/5
    bounds=[K(2),K(2),Z1]*2+[Z2,Z3,Z3]
    require(all(mag(p)<t for p,t in zip(params,[5,2,1,3,2,2,2,2])), 'parameter bounds')
    require(all(mag(p)<t for p,t in zip(slopes,bounds)),'slope bounds')
    require(mag(k+l)<K(5)/2,'endpoint')
    dt=U/500
    R=K(275)/2000
    T=K(1367)/10000
    require(absval(-gamma/omega)-2*dt>K(252)/1000,'linear coefficient')
    require(1/omega+5*dt<K(127)/100,'quadratic coefficient')
    require(mag(-a*2-d1-d2-l*L)<K(177)/1000,'location')
    require(K(177)/1000*dt < (R-T)*2*K(252)/1000,'window inclusion')
    pcost=(T-G)*(T-2*gamma+G)/(2*omega)
    pchange=mag(a+l*T+k*(T*T/2))
    require(pcost+dt*pchange<0,'axial threshold')
    require(pchange<K(113)/1000 and pcost<-K(24)/100000,'axial margin')
    margin=(R-h)*(gamma-h-R)/omega
    require(margin>K(32)/100000,'diagonal margin')
    x,y=L/2-R,L/2+R
    for d,b,other in [(d1,b1,d2),(d2,b2,d1)]:
        for change in [d-b-u*x-k*(x*x),-a*2-other-b-(l*2+u)*y-k*(y*y)]:
            require(mag(change)<K(144)/1000 and dt*mag(change)<margin,'middle option')
    bounds0 = (K(3)/4,K(3)/4,half)*2+(half,)*3
    curvature = [K(254)/100]*6+[K(127)/100]*3
    errors = [z/6+j/60+2*z*s+j*s*s
              for z,j,s in zip(bounds,curvature,bounds0)]
    total=8*(sum(errors)+sum(errors[6:])+K(5)/12)
    require(total<300 and min(weights)>K(39)/1000,'uniform error')
    require(max(2*z+2*j for z,j in zip(bounds,curvature))*dt<min(weights),'signs')
    require(16*16 > sum(t*t/s for t,s in zip(curvature[3:],weights)),
            'thin square bound')
    print('Parameter responses',*(dec(mag(row),6) for row in params))
    print('Slope responses',*(dec(mag(row),6) for row in slopes))
    print('Uniform error coefficient at most',dec(total,6),'< 300')


def maxima():
    even=K(6544,1552,-872,4167)
    fat=K(-6617,2789,-252,5556)
    thin=K(-3272,-776,436,4167)
    require(even<14*(22-14*alpha) and thin<5*(8-5*alpha),'finite records')
    return even,fat,thin


def separation():
    for j,peak in enumerate(maxima()[:2]):
        ps,t=grid(j,0)
        require(peak==summary(j,0,False)[1],'peak')
        for k,factor in [(0,K(1)/13),(1,U)]:
            pp=ps
            for i in range(1,16):
                pp=list(split(pp,lambda p:8*p[k]-i))
            vertices=set(p for cell in pp for p in cell)
            for p in vertices:
                require(peak-value(*p,j,0)>=factor*absval(r(4*p[k])),'separation')
            print('PASS distance bound, parity',j,'coordinate',k,'vertices',len(vertices))
    require(maxima()[2]==summary(1,1,False)[1],'thin peak')
    require(8*(sum(weights)-c)/12==maxima()[2],'thin bound')


def norm_checks():
    # Check the two generators and exact Taylor expansion using trilinearity.
    from itertools import product as tuples
    A=[[K(13),K(-5),K(-17)/8],[K(24),K(-10),K(-4)],[K(24),K(-14),K(-3)]]
    def act(v):
        return tuple(V(row).dot(v) for row in A)
    from waves import w
    u=(U,alpha,4*h)
    require(act(u)==tuple(w*t for t in u),'eigenvector')
    # Matrices of the cubic det. A^2 on a column is A applied twice.
    def det(x,y,z):
        a,b,c=x
        d,e,f=act(y)
        g,h0,i=act(act(z))
        return 8*(a*(e*i-f*h0)-b*(d*i-f*g)+c*(d*h0-e*g))
    def coefficients(cols):
        t={}
        for key in tuples(range(3),repeat=3):
            s=tuple(key.count(j) for j in range(3))
            t[s]=t.get(s,Z)+det(*(cols[i] for i in key))
        return t
    raw=coefficients(basis(3))
    require(all(v.d==1 for v in raw.values()),'integer determinant')
    local=coefficients([u,(Z,U,Z),(Z,Z,U)])
    require(all(v==0 for t,v in local.items() if t[0]>=2),'vanishing')
    aa,bb,cc=[absval(local[1,2-j,j]) for j in range(3)]
    require(aa<3954 and bb<107 and cc<202,'quadratic terms')
    require([local[0,3-j,j] for j in range(4)]==[828,1140,-12,-57],'cubic terms')
    require((3954+2*107+4*202)*100+828+2280+48+456<100**3,'norm')
    print('PASS cubic determinant and separation at scale 1/(100 sqrt(n))')


def possible(xmax,ymax):
    # Blocks [N,2N), starting at 1001.
    cap=(100*max(xmax,ymax))**2
    def rat(N):
        x=alpha
        u,v,a,b=0,1,1,0
        while True:
            m0=fl(x)
            p,q=m0*a+u,m0*b+v
            if q>N:
                return a,b
            u,v,a,b=a,b,p,q
            x=1/(x-m0)
    den=10**45
    num=fl(2*h*den)
    N=1001
    while N<=cap:
        p,q=rat(N)
        require(q>0 and q<=N and absval(q*alpha-p)*N<1,'approximant')
        inv=pow(p,-1,q)
        M=2+xmax*q//N
        for t in range(-M,M+1):
            first=N+(inv*t-N)%q
            for n in range(first,min(2*N,cap+1),q):
                r0=n*num%den
                if min(r0,den-r0)*n > ymax*den+n*n:
                    continue
                if n*absval(r(n*alpha))<=xmax and n*absval(r(n*2*h))<=ymax:
                    yield n
        N*=2


def remaining():
    peaks=maxima()
    test=set()
    total=0
    for n in possible(300,3900):
        total+=1
        diff=peaks[n%2]-predicted(n,0)
        if n*diff<=300:
            test.add((n,0))
    for n in possible(10,40):
        if n%2:
            test.add((n,1))
    print('Coarse hits for even and odd-fat',total)
    print('Remaining pairs',len(test),sorted(test))
    return sorted(test)


def write_large(path):
    # Only for optional regeneration of late.txt.
    from math import lcm
    from calc import solve
    lines=[]
    for n,e in remaining():
        value,x,_,_ = solve(n,e)
        d=lcm(*(v.denominator for v in x))
        lines.append(' '.join(map(str,[n,e]+[int(v*d) for v in x])))
    path.write_bytes(('\n'.join(lines)+'\n').encode())


def over14():
    # The exceptional four-direction board and its improved all-lines cover.
    import json
    d=json.loads(Path(__file__).with_name('side14.json').read_text(encoding='ascii'))
    price=d['allPrices']
    den=d['allDen']
    require(den>0 and all(t[3]>=0 and t[0]**2+t[1]**2>0 for t in price),'14 prices')
    require(Fraction(2*sum(t[3] for t in price),den)==Fraction(373,17),'14 cost')
    require(all(sum(v for a,b,c,v in price if a*i+b*j+c==0)>=den
                for i in range(14) for j in range(i%2,14,2)),'14 coverage')
    weights=d['fourPoints']
    pden=d['fourPointsDen']
    require(sum(t[2] for t in weights)==22*pden and pden>0,'four mass')
    require(len(set((i,j) for i,j,t in weights))==len(weights),'distinct')
    require(all(0<=i<14 and 0<=j<14 and (i+j)%2==0 and 0<t<=pden for i,j,t in weights),
            'four sites')
    for a,b in [(1,0),(0,1),(1,1),(1,-1)]:
        masses={}
        for i,j,t in weights:
            value=a*i+b*j
            masses[value]=masses.get(value,0)+t
        require(max(masses.values())<=2*pden,'four capacity')
    require(14*(K(373)/17-14*alpha)<maxima()[0],'all lines at 14')
    print('PASS four-direction optimum 22 and all-lines upper bound 373/17 at 14')


def check_price(n,e,v):
    if (n,e) in [(14,0),(5,1)]:
        require(v==(22 if n==14 else 8),'record equality')
        return
    peak=maxima()[0 if n%2==0 else 1+e]
    err=n*(K(v.numerator)/v.denominator-n*alpha)
    require(err<peak,('large price',n,e,dec(err,10)))


def final_checks():
    from census import invoice
    control()
    separation()
    norm_checks()
    over14()
    rows=Path(__file__).with_name('late.txt').read_text(encoding='ascii').splitlines()
    for row,(n,e) in zip(rows,remaining(),strict=True):
        check_price(n,e,invoice(row,n,e))
    print('PASS complete coverage of all large candidates and the late upper bounds')


if __name__=='__main__':
    from census import census
    final_checks()
    census(check_price)
    print('PASS finite and exceptional price comparisons')
