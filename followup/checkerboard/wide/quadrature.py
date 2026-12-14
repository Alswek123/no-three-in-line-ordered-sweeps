"""Strict one-sided checkerboard bounds via midpoint quadrature.

Only integer arithmetic and the ordered cubic field. Python 3.10+.
See finite-rate.md for the midpoint argument and notation.
"""
from pathlib import Path
import sys
from itertools import product, combinations
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'exact'))
from dual import solve, inspect, cell, Aknots, Bknots, value
from check import constants, require, K, alpha, p, g, m, h

P,Q = solve()
kappa = -P[1][0]
ell = -Q[0][1]/kappa
jump = 1-2*h-ell
unit = 10**7
Z = K()


def price_data():
    constants()
    require(4*(inspect(P,Aknots)+inspect(Q,Bknots))==alpha,'integral')
    count = sum(cell(P,Q,i) for i in product(range(4),repeat=4))
    require(count==31,'cover cells')
    require(0<kappa and 2*m==g-h and 1-g==p+h and
            1-p==alpha/2 and 2*m==1-p-2*h,'parameters')
    require([a for a,b,c in P]==[0,-kappa,0,-kappa],'diagonal curvature')
    require([a for a,b,c in Q]==[kappa/2,0,kappa/2,0],'axial curvature')
    for polys,knots,want in ((P,Aknots,(2*(ell-p),jump,jump)),
                             (Q,Bknots,(h/2,h/2,ell-g))):
        for i,w in enumerate(want):
            a,b,_ = polys[i]
            c,d,_ = polys[i+1]
            require(w>0 and 2*(c-a)*knots[i+1]+d-b==kappa*w,'slope jump')
        require(2*polys[3][0]+polys[3][1]==0,'central slope')
    require(4*m*kappa/3<K(554)/1000 and 26*kappa/10<K(327)/100,'quadrature error')
    print('PASS dual, curvatures and all six jumps')


def down(z):
    require(0<=z<=4,'coefficient')
    lo,hi = 0,4*unit+1
    while hi-lo>1:
        t = (lo+hi)//2
        if t<=unit*z:
            lo = t
        else:
            hi = t
    return lo


def phases(n,e,target):
    # Each term w * dist((A*T+B*H+C)/2, 2Z)^2.
    forms = [(down(kappa*h),2,1,2*n),(down(kappa*h),2,-1,2*n),
             (down(2*kappa*(ell-g)),2,-2,0)]
    for r in (e,e+1-n):
        forms += [(down(2*kappa*(ell-p)),2,0,-2*r-2),
                  (down(kappa*jump),1,2,-2*r-2),
                  (down(kappa*jump),1,-2,-2*r-2)]
    # The Hessian is independent of the choices of nearest multiples.
    aa = sum(w*a*a for w,a,b,c in forms)
    ab = sum(w*a*b for w,a,b,c in forms)
    bb = sum(w*b*b for w,a,b,c in forms)
    det = aa*bb-ab*ab
    require(aa>0 and det>0,'positive definite')
    best = None
    checks = 0
    for i,j in product(range(4),repeat=2):
        options = []
        for w,a,b,c in forms:
            lo = a*i+b*j+c+min(a,0)+min(b,0)
            hi = a*i+b*j+c+max(a,0)+max(b,0)
            # A nearest multiple 4q is at most two from the argument.
            options.append(range(-((2-lo)//4),(hi+2)//4+1))
        require(all(options),'empty interval')
        for q in product(*options):
            ac = bc = cc = 0
            for (w,a,b,c),s in zip(forms,q):
                d = c-4*s
                ac += w*a*d
                bc += w*b*d
                cc += w*d*d
            # Global minimum of this quadratic, even off the current square.
            num = cc*det-(bb*ac*ac-2*ab*ac*bc+aa*bc*bc)
            checks += 1
            if best is None or num<best:
                best = num
    low = best//(4*det)
    require(low>=target,('phase minimum',low))
    print('PASS phases',n,e,'choices',checks,'penalty >=',low,'/',unit)


def bill(n,e):
    # Include every level of the prescribed parity strictly inside [-n,n].
    def charge(r,polys,cuts):
        result = Z
        for s in range(-n+1,n):
            if (s-r)%2:
                continue
            x = K(n-abs(s))/n
            i = next(i for i in range(4) if cuts[i]<=x<=cuts[i+1])
            result += value(polys[i],x)
        return result
    return (4*charge(1-n,Q,Bknots)+2*charge(e,P,Aknots)
            +2*charge(1-n+e,P,Aknots))


def small():
    # At n=5 the four sum levels of colour one give cost 8.
    example = [(0,1),(0,3),(1,0),(1,4),(3,0),(3,4),(4,1),(4,3)]
    require(len(set(example))==8 and all(0<=x<5 and 0<=y<5 and (x+y)%2==1
            for x,y in example),'example')
    require(all((x-u)*(b-v)!=(y-v)*(a-u) for (u,v),(x,y),(a,b)
            in combinations(example,3)),'collinear triple')
    count = 0
    for n in range(1,321):
        for e in range(1+n%2):  # the two even-board costs coincide
            cost = (K(2) if (n,e)==(1,0) else K(8) if (n,e)==(5,1)
                    else bill(n,e))
            goal = -K(1)/3 if n%2==0 else (K(9)/20 if e==0 else K(3)/5)
            require(n*(cost-n*alpha)<goal,('bound',n,e))
            count += 1
    print('PASS',count,'finite costs through side 320 and the eight-point example')


if __name__=='__main__':
    price_data()
    phases(0,0,8985000)
    phases(1,0,1300000)
    require(K(554)/1000+K(327)/32000-K(8985)/10000 < -K(1)/3,'even bound')
    require(K(554)/1000+K(327)/32000-K(130)/1000 < K(9)/20,'odd zero bound')
    require(K(554)/1000+K(327)/32000 < K(3)/5,'odd one bound')
    small()
