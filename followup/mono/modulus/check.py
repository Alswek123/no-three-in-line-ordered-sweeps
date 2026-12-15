"""Exact checks for the two further modulus notes. Python 3.10+."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'checkerboard'/'exact'))
from algebra import K, w
from check import alpha, constants, p, h, g, c, d, e, f, require
from dual import solve, cell, inspect, value, Aknots, Bknots

M = 10**24
AM = 1576823396873808450546493
GM = 1322804259402982144544651
gamma = 2*(1-p-2*h)


def prices():
    A,B = solve()
    require(sum(cell(A,B,t) for t in product(range(4),repeat=4)) == 31,'four-price cover')
    a,b = 4*inspect(B,Bknots),4*inspect(A,Aknots)
    require(a+b == alpha and a > K(412)/1000 and b > 1, 'costs')
    require(4*B[0][2] == alpha, 'endpoint')
    for (u,v,r),lo,hi in zip(B,Bknots,Bknots[1:]):
        require(-1 <= 2*u*lo+v <= 2*u*hi+v <= 0, 'axial slope')
    for (u,v,r),lo,hi in zip(A,Aknots,Aknots[1:]):
        require(0 <= 2*u*hi+v <= 2*u*lo+v, 'diagonal slope')
    for fn,k in [(A,Aknots),(B,Bknots)]:
        for i in (1,2,3):
            require(2*fn[i-1][0]*k[i]+fn[i-1][1] <= 2*fn[i][0]*k[i]+fn[i][1],
                    'derivative jump')
    require(A[0] == (K(),)*3 and A[2][0] == 0 and A[1][0] == A[3][0] and
            0 < -2*A[1][0] < K(2512)/1000, 'diagonal curvature')
    require(2*(c-p+1-d) == gamma and gamma < K(1323)/1000, 'intervals')
    require(2*A[1][0]*p+A[1][1] > 0 and A[3][0]*2+A[3][1] == 0, 'diagonal endpoints')
    t = w-4
    l = (26976+28050*t+2677*t*t)/55338
    sig,delta = 2+g-3*p-2*h,1-2*h-g
    T = 2*(c-p)*(2*l-c-p)+2*h*(l-p)+((p-l)*(p-l)-(g-l)*(g-l))/2+h*h/8
    require(2*(l*l-(g-l)*(g-l)) == alpha*T and
            4*g == alpha*sig-delta*gamma,'both endpoint coefficients')
    require(B[0][0]*2*T == 1 and B[0][1]*T == -l and
            A[1][0]*T == -1 and A[1][1]*T == 2*l,'zero tilt')
    require(2**2*100**2 < 13**2*9**2*3,'integrated periodic remainder')
    err = 2+F(2512,1000)*(F(1323,3000)+F(78,1000))
    require(err < F(331,100), 'error constant')
    require(F(93,100)*F(28,100)-F(7,100)*F(331,100)>F(28,1000),'one percent')
    require(2*(F(29,100)+F(331,100))<F(12,100)*100,'missing labels')
    print('PASS prices, tilt endpoints, curvature, one-percent arithmetic')


def local_bound():
    require(-1 < M*alpha-AM < 1 and -1 < M*gamma-GM < 1, 'rounded constants')
    # An upper bound for q when m=2q+X+Y. For the minimum q see q0 below.
    end = 12_000_000
    require((end-2)**2 > 3360**2*end,'tail')
    require(end>2 and GM>0,'tail monotonicity')
    count, near = 0, []
    for m in range(20,end):
        q0 = (m-1)//2
        # The largest k with 2Mk <= (AM+1)m. Test it even if it is just above alpha*m/2.
        rem = ((AM+1)*m) % (2*M)
        if 100*q0*(rem-2*m) >= 56*M:
            continue
        # A smaller k increases the remainder by 2M or more.
        require(100*q0*(rem-2*m+2*M) > 56*M,'next integer')
        remg = (GM*m)%M
        distance = min(remg, M-remg)-m
        require(m*distance>300*(m*rem+8*M),'second count')
        near.append(m)
        count += 1
    require(near==[197941,395882,593823,3370399],'exception list')
    print('PASS',end-20,'integer intervals, second count excludes',count,near)


def small():
    # Capacity two and cost per point at least unit, separately for each colour.
    sheets = [
        (5,[{0:1,6:1},{0:1,6:1},{2:1,4:2,6:3,8:2,10:1},
            {-4:2,-2:3,0:4,2:3,4:2}]),
        (3,[{0:1,6:1},{0:1,6:1},{3:1,5:2,7:2,9:1},{-3:1,-1:2,1:2,3:1}])]
    for parity,(unit,sheet) in enumerate(sheets):
        require(all(v>=0 for row in sheet for v in row.values()),'nonnegative')
        for x,y in product(range(7),repeat=2):
            if (x+y)%2==parity:
                require(sum(row.get(j,0) for row,j in zip(sheet,(x,y,x+y,x-y)))>=unit,'cell')
        require(2*sum(sum(row.values()) for row in sheet)<11*unit,'seven board')
    # Lower and upper endpoints for alpha. The supplied table is an upper
    # bound on a single block, in order of X+Y.
    lo,hi = F(15768,10000),F(15769,10000)
    require(K(lo.numerator)/lo.denominator < alpha < K(hi.numerator)/hi.denominator,'bracket')
    for q,row in [(2,(3,3,4)),(3,(4,5,6)),(6,(9,10,10)),
                  (7,(10,11,12)),(8,(12,13,14)),(9,(14,14,15))]:
        for j,k in enumerate(row):
            r = F(2*q+j,2)
            require(r==7 or hi*r<k+1,'integral bound')
            require(lo*r-k >= F(15,100),'local saving')
        require(q*lo-F(15,100) >= q+1,'repetition')
        require(F(15,100)-F(1,100)*q*hi > F(7,1000),'excess')
    require(F(4,3)*F(101,100)+F(7,1000) < lo,'one period')
    require(5*lo-F(779,100)-F(7,100)-F(79,5000)>F(7,1000),'four and five periods')
    print('PASS both seven-board tables and all small quotients')


if __name__=='__main__':
    constants()
    prices()
    small()
    local_bound()
