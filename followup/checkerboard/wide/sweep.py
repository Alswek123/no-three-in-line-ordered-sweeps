"""Cross-check the 50 finite directions by exact piecewise quadratic maximization.

Shares the cubic field, parameter definitions and table reader with the first
method. Does not call universal.py or the density/interval routines.
"""
from collections import defaultdict
from math import gcd, isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'exact'))
from check import read, constants, p, m, h, require
from algebra import K

Z, ONE = K(), K(1)
EMPTY = (Z, Z, Z)
SCALE = 10**20


def add(event, a,b,c,sign):
    return tuple(old+q*sign for old,q in zip(event,(a,b,c)))


def cut(events, l,r, a,b,c):
    if l<r:
        events[l] = add(events[l],a,b,c,1)
        events[r] = add(events[r],a,b,c,-1)


def triangle(events, knots, mass):
    # On the half with apex L, write the density as B*(t-L)+A*(t-L)^2.
    # The opposite half uses the same signed differences with the last apex.
    order = sorted((x,i) for i,x in enumerate(knots))
    for (l,i),(r,j),(s,k) in (order,order[::-1]):
        if l==r:
            continue
        scale = 3*mass/abs_diff(l,s)
        x,y = 1/(r-l),1/(s-l)
        if i==0:
            B,A = 2*scale*x, -scale*x*(x+y)
        elif j==0:
            B,A = Z, scale*x*x
        else:
            B,A = Z, scale*x*y
        cut(events,min(l,r),max(l,r),A,B-2*A*l,l*(A*l-B))


def abs_diff(x,y):
    return max(x,y)-min(x,y)


def terms(events,a,b,table,inner=False):
    # The centered square has coordinates (x+y-1)/2 and (x-y-1)/2.
    for first,second in [(a,b),(b,a)]:
        for A in (first,-first):
            for B in (second,-second):
                u,v = K(-A-B)/2,K(A-B)/2
                for points,mass in table:
                    knots = [u*(1-p-m*x)+v*m*y for x,y in points]
                    triangle(events,knots,m*mass/2)
                rad2 = 16*(u*u+v*v)-28*u*v
                require(rad2.y==rad2.z==0 and rad2.d==1 and rad2.x>0,'sphere')
                floor = isqrt(rad2.x*SCALE*SCALE)
                center = (1-p)*(u+v)/2
                # The negative control shrinks the support and the height.
                radius = h*K(floor if inner else floor+1)/(4*SCALE)
                height = K(SCALE)/(floor+1 if inner else floor)
                cut(events,center-radius,center+radius,Z,Z,height)


def peak(events):
    a,b,c = EMPTY
    best = Z
    end = None
    count = 0
    for t,(A,B,C) in sorted(events.items()):
        if end is not None:
            count += 1
            best = max(best,(a*t+b)*t+c,(a*end+b)*end+c)
            if a<0 and 2*a*end+b>0 and 2*a*t+b<0:
                best=max(best,c-b*b/(4*a))
        a,b,c=a+A,b+B,c+C
        end=t
    require((a,b,c)==EMPTY,'nonzero final coefficients')
    return best,count


def test(a,b,table):
    events = defaultdict(lambda:EMPTY)
    terms(events,a,b,table)
    top,count = peak(events)
    cap = 1 if a%2 and b%2 else 2
    require(0<top<=cap,('cap',a,b))
    # Report an outward decimal upper bound on the fraction of capacity.
    low,high=0,10**9
    while low+1<high:
        t=(low+high)//2
        if top*10**9 <= cap*t:
            high=t
        else:
            low=t
    print(a,b,count,high,flush=True)
    return count,high


def negative_control():
    # These violations concern the older table with the sphere, outside
    # the four directions it was designed to accommodate.
    old_path=Path(__file__).resolve().parents[1]/'exact'/'triangles.txt'
    table=list(zip(*read(old_path)))
    for a,b,threshold in ((3,1,1227),(2,1,2049)):
        events=defaultdict(lambda:EMPTY)
        terms(events,a,b,table,inner=True)
        top,_=peak(events)
        require(top*1000>threshold,('missed known overload',a,b))
        print('CONTROL old table exceeds',threshold,'/ 1000 at',a,b,flush=True)


if __name__=='__main__':
    constants()
    negative_control()
    tris,masses=read(Path(__file__).with_name('wide.txt'),expected=133)
    table=list(zip(tris,masses))
    checks=[test(a,b,table) for a in range(2,19) for b in range(1,a)
            if gcd(a,b)==1 and a*(1 if a%2 and b%2 else 2)<19]
    require(len(checks)==50,'direction count')
    print('PASS',len(checks),'directions,',sum(x for x,_ in checks),
          'spans, maximum fraction at most',max(y for _,y in checks),'/ 10^9')
