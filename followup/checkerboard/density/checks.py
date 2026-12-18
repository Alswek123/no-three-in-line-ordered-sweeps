"""Supplementary identities, dictionary membership and deliberate bad inputs."""
from itertools import combinations
from fractions import Fraction as R
from field import K, Z, U, w, a,b,q, A,B,L,h,g,F,E,H,W,alpha,floor_n
from witness import outer,middle,area,meet,project,density,expanded
from energy import PRICES
from angles import maximum,D

def corners():
    r=(q-b)/2
    s=(q+b)/2
    minus=((Z,b),(Z,a),(1-a,U),(q-1,U),(r,s))
    plus=((b,Z),(s,r),(U,q-1),(U,Z))
    X={x for x,y in minus+plus}
    Y={y for x,y in minus+plus}
    def allowed(x,y):
        return 0<=x<=1 and 0<=y<=1 and b<=x+y<=q and (-a<=x-y<=-b or b<=x-y<=q)
    S={(x,y) for x in X for y in Y if allowed(x,y)}
    for poly in (minus,plus):
        for u,v in zip(poly,poly[1:]+poly[:1]):
            for j,V in enumerate((X,Y)):
                if v[j]==u[j]:continue
                for z in V:
                    t=(z-u[j])/(v[j]-u[j])
                    if 0<=t<=1:
                        S.add(tuple(x+t*(y-x) for x,y in zip(u,v)))
    assert all(allowed(x,y) for x,y in S)
    assert len(S)==47
    assert sum(area(t)!=0 for sign in (1,-1)
               for t in combinations(sorted(p for p in S if sign*(p[0]-p[1])>0),3))==3553
    assert S=={p for t,c in outer() for p in t}
    assert len({tuple(sorted(t)) for t,c in outer()})==107
    assert all(not meet(t,u) for (t,x),(u,y) in combinations(middle(),2))
    print('PASS 47 intersections, 3553 candidates, 107 distinct outer triangles')
    print('PASS the 16 middle triangles have disjoint interiors')


def prices():
    v=(H*H-15*g*g/4)/(2*H-4*g)
    d=2*v-H
    c=g*(v-g)
    omega=2-3*v+H*d
    assert H*d==4*c+g*g/4
    assert K(259)/1000<v<K(260)/1000
    assert K(169)/1000<d<K(170)/1000
    assert v-g>K(178)/1000 and omega>1 and H<1 and H>v
    def mid(r):
        return K(3)/4-v+c-(1-v)*(r-U/2)
    def inner(r):
        x=r-U/2
        return mid(r)-v*x-x*x-c
    def outer0(r):
        return (1-r)*(1+r-2*v)
    def P(r):return (r-H)*(r-d)/2
    def N(r):return P(r)+(r-F)*(E-r)/2
    def I(f,s,t):
        return (t-s)*(f(s)+4*f((s+t)/2)+f(t))/6
    assert inner(A)==mid(A) and outer0(B)==mid(B)
    assert 4*(I(inner,Z,A)+I(mid,A,B)+I(outer0,B,U)
              +I(P,H,F)+I(N,F,E)+I(P,E,W))==2*omega
    for r in (Z,U,K(2)):
        for t in (Z,U,K(2)):
            assert outer0(r)+inner(t)+P(r+t)+P(r-t)==omega
            assert mid(r)+mid(t)+N(r+t)==omega
    print('PASS price identities and integrated cost 2')

def arith():
    assert g*L==h and A+B==1 and B-A==2*g and W*L==1
    assert W-H==1-g and 2*g<H
    assert 63504<10**6*h<63505
    assert 64000*(4-62*h)*(4-62*h)>4*62
    assert 10361*g<2000*A
    assert 49*g<4<50*g and 98<125*L
    assert [sum(map(abs,row)) for row in PRICES]==[3858,2001,1743,2081,978,725]
    assert max(2*3858+2001,1743+2081+978+max(978,725))<9800
    for denominator,ratio in [(13000000,R(2,17)),(150000,R(1,31))]:
        assert 24+ratio+R(12500,denominator)<R(2411865,100000)
    assert R(169,25)*4>17*R(79,50)
    assert 50>31*R(79,50)
    # pi > 3.141, used only in the angle bound here.
    for t in [R(1,64), R(1,62)+R(61,62)*R(2,10000)]:
        assert t*600<R(3141,1000)**2
    for name,value in [('alpha',alpha),('g',g),('h',h),('cap',4/h),
            ('packs',h/4),('loss62',(4-62*h)*(4-62*h)/(4*62))]:
        print(name,'floor at 1e13',floor_n(value,10**13))
    print('PASS peak, deletion, short displacement and angular margins')

def reject(title,func):
    try:func()
    except AssertionError:print('REJECT',title)
    else:raise AssertionError('negative control passed: '+title)

def controls():
    T=list(outer())
    (p,x),(r,y)=T[:2]
    e=x/2
    wrong=[(p,x-e),(r,y+e)]+T[2:]
    assert all(w>0 for t,w in wrong) and sum((w for t,w in wrong),Z)==1
    def test():
        project(wrong,[(1,0)],[(Z,U,U)])
        project(wrong,[(0,1)],[(Z,U,U)])
        project(wrong,[(1,1),(1,-1)],[(-a,-b,U),(b,q,U)])
    reject('mass transfer preserving total and signs',test)
    reject('false outer height of 10.35',lambda:density(T,U*207/20))
    # A very precise upper estimate above 2 alone need not prove infeasibility.
    # We test the checker's ability to reject this changed number.
    def angle():
        peak,_=maximum([(t,m*112/100) for t,m in expanded()],2,1)
        assert peak<2*D
    reject('12 percent increase in the angular input',angle)

if __name__=='__main__':
    corners();prices();arith();controls()
