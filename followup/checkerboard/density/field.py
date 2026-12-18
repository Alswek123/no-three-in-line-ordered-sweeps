"""Arithmetic at the root w in (4,5) of w^3-24w+14. Standard library only."""
from functools import total_ordering
from math import gcd


@total_ordering
class K:
    """(x+y*w+z*w^2)/d reduced with positive denominator."""
    __slots__ = ('x', 'y', 'z', 'd')

    def __init__(self, x=0, y=0, z=0, d=1):
        if not d:
            raise ZeroDivisionError
        g = gcd(x,y,z,d)
        if d < 0:
            g = -g
        self.x, self.y, self.z, self.d = x//g, y//g, z//g, d//g

    def parts(self):
        return (self.x, self.y, self.z, self.d)

    def __repr__(self):
        return 'K' + repr(self.parts())

    def __neg__(self):
        return K(-self.x, -self.y, -self.z, self.d)

    def __add__(self, other):
        if isinstance(other, int):
            return K(self.x + self.d*other, self.y, self.z, self.d)
        a,b,c,d = other.parts()
        x,y,z,h = self.parts()
        return K(x*d+h*a, y*d+h*b, z*d+h*c, h*d)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        x,y,z,h = self.parts()
        if isinstance(other, int):
            return K(x*other,y*other,z*other,h)
        a,b,c,d = other.parts()
        s,t = y*c+z*b, z*c
        return K(x*a-14*s, y*a+x*b+24*s-14*t, z*a+y*b+x*c+24*t, h*d)

    __rmul__ = __mul__

    def inv(self):
        # Cross the last two rows of the multiplication matrix.
        a,b,c,d = self.parts()
        x = (a+24*c)**2 - b*(24*b-14*c)
        y = c*(24*b-14*c) - b*(a+24*c)
        z = b*b - c*(a+24*c)
        return K(x*d, y*d, z*d, a*x-14*c*y-14*b*z)

    def __truediv__(self, other):
        return self * (K(other) if isinstance(other,int) else other).inv()

    def __rtruediv__(self, other):
        return self.inv() * other

    def __hash__(self):
        if self.y == self.z == 0 and self.d == 1:
            return hash(self.x)
        return hash(self.parts())

    def __eq__(self, other):
        if isinstance(other, int):
            return self.y == self.z == 0 and self.x == other*self.d
        return isinstance(other,K) and self.parts() == other.parts()

    def sign(self):
        if self.x == self.y == self.z == 0:
            return 0
        # 4 < w < 5. Refine the bracket [l/h,(l+1)/h].
        l,h = 4,1
        while True:
            x,y,z = self.x*h*h, self.y*h, self.z
            a,b = y*l,y*(l+1)
            c,d = z*l*l,z*(l+1)**2
            if x+min(a,b)+min(c,d) > 0:
                return 1
            if x+max(a,b)+max(c,d) < 0:
                return -1
            h *= 2
            m = 2*l+1
            l = m if m**3-24*m*h*h+14*h**3 < 0 else m-1

    def __lt__(self, other):
        return (self-other).sign() < 0


w = K(0,1)
b = (w-4)/6
a = 2*b*b+3*b+K(1)/3
q = -2*b*b-b+K(5)/3

Z,U=K(0),K(1)
m=1/(a+4*b+2)
p=a*m
h=2*b*m
L=1-p
alpha=2*L
g=h/L
A=m/L
B=1-A
F=1-g/2
E=1+g/2
W=1/L
H=W+g-1
if not __debug__:
    raise ValueError('Run without -O')
assert 401*alpha*alpha*alpha-1744*alpha*alpha+2240*alpha-768==0
assert 1576823<10**6*alpha<1576824
assert g==U/2-A and 4*g*g*g-20*g*g+14*g-1==0
assert 0<2*g<H<F<E<W and 2*A==W-H-g and 2*A/g>U*10361/1000
assert A*q==1-H and b*A==g/2 and A*a==W-1
assert 62987380<4*10**6/h<62987381
assert 0<g and 49<4/g<50

def floor_n(x,scale):
    """Return the exact floor after multiplying by a positive integer."""
    assert scale>0
    lo,hi=0,1
    if x<0:
        return -floor_n(-x,scale)-int((-x*scale).d!=1 or x.y!=0 or x.z!=0)
    while x*scale>=hi:
        lo,hi=hi,2*hi
    while hi-lo>1:
        c=(hi+lo)//2
        if x*scale>=c:lo=c
        else:hi=c
    return lo
