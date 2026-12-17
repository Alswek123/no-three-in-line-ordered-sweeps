"""Two upper bounds for G on the contact mask and exact comparisons.
Use the supports and tiles C++ checkers for the pointwise inequality.
Standard Python 3.10+.
"""
from hashlib import sha256
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path


def need(x):
    if not x: raise ValueError('contact check failed')


def thresholds():
    def cubic(t):
        return t**3+12*t*t+24*t-18
    lo=Q(576092348505451847,10**18)
    hi=lo+Q(1,10**18)
    need(cubic(lo)<0<cubic(hi))
    def l(t): return (792+252*t+34*t*t)/1203
    def h(t): return (342-438*t-40*t*t)/1203
    # Opposite monotonicities. The rectangle encloses the actual pair.
    for L in (l(lo),l(hi)):
        for H in (h(lo),h(hi)):
            alpha=2*L
            need(Q("1.5768233968738")<alpha<Q("1.5768234"))
            a,b=L/2-H,L/2+H
            f,e=L-H/2,L+H/2
            g=1-L+H
            need(int(a*10**7)==3307010 and int(b*10**7)==4577106)
            need(int(f*10**7)==7566593 and int(e*10**7)==8201640)
            need(int(g*10**7)==2750930 and int(L*10**7)==7884116)
            need(int(2*a*10**6)==661402 and int(2*b*10**6)==915421)
    return Q("1.5768233968738")


def read():
    src=Path(__file__).with_suffix('.dat').read_bytes().replace(b'\r\n',b'\n')
    need(sha256(src).hexdigest()=='8527a35176d7b17237912a9fca382efc74b3bdec7ba8a5e315bd9094632f0b8f')
    h,*q=[list(map(int,t.split())) for t in src.splitlines()]
    need(h==[72,297,1000000] and len(q)==72)
    for row in q: need(len(row)==298 and 0<=min(row)<=max(row)<=64000000)
    return q


def trapezoid(q):
    n=64
    t=10**6*n
    unit=10**12
    cost=0
    for row in q:
        for p,r in zip(row,row[1:]):
            for i in range(n+1):
                z=p*(n-i)+r*i
                a=isqrt((unit*z)**2*z//t**3)+1
                cost+=a*(1 if i in (0,n) else 2)
    return Q(cost,2*n*unit*72*297)


def antiderivative(q):
    # Rounding the integral on each span in units of 10^-14.
    R=10**14
    S=10**20
    total=0
    for row in q:
        for p,r in zip(row,row[1:]):
            a,b=sorted((p,r))
            if a==b:
                num=isqrt(a**3*S*S)+1
                den=S*10**9
            else:
                num=2*(isqrt(b**5*S*S)+1-isqrt(a**5*S*S))
                den=5*(b-a)*S*10**9
            total+=(num*R+den-1)//den
    return Q(total,72*297*R)


if __name__=='__main__':
    alpha=thresholds()
    z=Q(3683500,1000000)
    q=read()
    for test in [trapezoid,antiderivative]:
        g=test(q)
        need(0<g<Q("3.678756"))
        k=2*alpha**2*z**3/(Q(355,113)*g)**2
        need(k>Q(93,50))
        print(test.__name__, 'G upper',g, 'floor(10^10 K lower)',k*10**10//1)
    print('PASS for the stated Z')
