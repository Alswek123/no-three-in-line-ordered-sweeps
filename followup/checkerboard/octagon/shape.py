"""Check the contact area in Polygons.pdf. Python 3.10+."""
from mask import LO, HI, check, Q
from itertools import product

# Closed interval arithmetic. The isolator is strictly inside (0,1).
class I:
    def __init__(self,a,b=None):
        self.a,self.b=Q(a),Q(a if b is None else b)
        check(self.a<=self.b,'ordered endpoints')
    def __add__(self,v):
        v=interval(v)
        return I(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,v):return self+(-interval(v))
    def __rsub__(self,v):return v+(-self)
    def __mul__(self,v):
        v=interval(v)
        t=[x*y for x,y in product((self.a,self.b),(v.a,v.b))]
        return I(min(t),max(t))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=interval(v)
        check(v.a>0,'positive divisor')
        return self*I(1/v.b,1/v.a)
    def __gt__(self,v):return self.a>interval(v).b
    def __lt__(self,v):return self.b<interval(v).a
    def __float__(self):return float((self.a+self.b)/2)

def interval(v):
    return v if isinstance(v,I) else I(v)

tau=I(LO,HI)
L=(792+252*tau+34*tau*tau)/1203
h=(342-438*tau-40*tau*tau)/1203
a,b=L/2-h,L/2+h
F,E=L-h/2,L+h/2
G=1-L+h
r0=(E+G)/2
u=a+G
v=1-a
w=(F+G)/2
check(0<G<a<b<w<r0<u<v<F<L<E<1,'shape order')
check(0<(F-G)/2<a and 0<h/2<1-L<a,'inactive edges')
check(0<h/L<I(1)/10,'gamma range')
A=[(F-a,a),(b,a),(b,E-b),(E-b,b),(a,b),(a,F-a)]
B=[(b,G-b),(w,G-w),(F,I(0)),(w,w-G),(b,b-G)]
C=[(L,E-L),(L,1-L),(v,a),(u,a),(r0,E-r0)]

def area(P):return sum(x*t-y*s for (x,y),(s,t) in zip(P,P[1:]+P[:1]))/2

def verify():
    for name,P,value in [('A',A,7*h*h/4),('B',B,(F-G)*(F-G)/2-(b-G)*(b-G)),
        ('C',C,(u-r0)*(u-r0)+(v-u)*(2*(a-E)+u+v)/2+(L-v)*(1-E))]:
        z=area(P)-value
        check(z.a<=0<=z.b and z.b-z.a<Q(1,10**15),'area check')
        print(name,len(P),'vertices, area',float(area(P)))
    ratio=(area(A)+area(B)+2*area(C))/(L*L)
    check(I('.2543100325051968')<ratio<I('.2543100325051970'),'area fraction')
    print('area fraction between .2543100325051968 and .2543100325051970')
    print('PASS')
if __name__=='__main__':verify()
