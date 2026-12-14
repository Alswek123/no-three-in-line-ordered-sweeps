"""Exact arithmetic companion to the arc notes, Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE/"checkerboard"/"exact"))
sys.path.insert(0, str(BASE/"hyperbola"))
from verify import upper
from check import K, constants, alpha, require
from dual import solve, cell, value, inspect, Aknots, Bknots


class Poly(dict):
    """Sparse bivariate polynomial in u and rho."""
    def __init__(self, v):
        super().__init__(v if isinstance(v, dict) else {(0,0): F(v)})

    def __add__(self, other):
        out = Poly(self)
        for k, x in Poly(other).items():
            out[k] = out.get(k, 0)+x
        return out

    __radd__ = __add__

    def __sub__(self, other):
        return self+Poly(other)*(-1)

    def __mul__(self, other):
        out = Poly({})
        for (a,b), x in self.items():
            for (c,d), y in Poly(other).items():
                k = a+c, b+d
                out[k] = out.get(k,0)+x*y
        return out

    __rmul__ = __mul__

    def __pow__(self, exponent):
        require(exponent>=0, "polynomial exponent")
        out = Poly(1)
        for _ in range(exponent):
            out *= self
        return out


def moments():
    u, r = Poly({(1,0):1}), Poly({(0,1):1})
    q = 6+u
    Q = q+r
    a = Q*F(16,5)+F(1,2)
    b = 2*q
    f = lambda t: 3*a**2*t-t**3
    B = f(b)
    C = f(b+2)-B
    J = 6*a**3-4*B+32*(q**3-q)
    H = (6*a**2-8)*Q*F(8,5)-2*a**3-32*Q**3
    for T,c in [(J,3619278), (H,74438)]:
        require(T[0,0]*1000==c and min(T.values())>=0,"positive polynomial")
    end = 1000*(H+(J*F(1,4)-C)*r)
    require(all(c>=0 for (i,j),c in end.items() if i>0),"terms involving u")
    residual = end-(49152*r**4+478464*r**3+306960*r**2-F(679953,2)*r+74438)
    require(all(c==0 for (i,j),c in residual.items() if i==0),"quartic")
    require(74438-478464//32==59486 and 679953-2*478464*3//16==500529,"tangent")
    require(500529**2 < 16*306960*59486,"discriminant")
    iso = 8*q**3-F(241,6)*q**2-8*q-8
    require(min(iso.values())>0,"isolated heavy block")
    print("PASS moments, heavy-block correction and both endpoints")


def rectangles():
    # x, y, x+y, x-y prices, omitted levels cost zero
    prices = [
      (3,4,0,2,5, [{},{0:1},{2:1,4:1},{-2:1,0:1}]),
      (4,5,0,3,6, [{0:1,2:2,3:1},{},{2:1,4:2},{-2:1,0:2}]),
      (5,6,0,3,8, [{},{0:1,2:1,4:1,5:2},{2:1,4:2,6:1},{-2:1,0:2,2:1}]),
      (7,7,0,5,10,[{0:1,6:1},{0:1,6:1},{2:1,4:2,6:3,8:2,10:1},
                     {-4:2,-2:3,0:4,2:3,4:2}]),
      (7,7,1,3,10,[{0:1,6:1},{0:1,6:1},{3:1,5:2,7:2,9:1},{-3:1,-1:2,1:2,3:1}]),
      (8,9,0,4,13,[{0:2,1:1,2:1,4:1,6:1,7:1},{0:1,1:1,7:1,8:1},
                   {4:1,6:2,8:2,10:2,12:1},{-4:1,-2:2,0:2,2:2,4:1}])]
    for a,b,e,unit,bound,w in prices:
        require(all(v>=0 for row in w for v in row.values()),"negative price")
        for x,y in product(range(a),range(b)):
            if (x+y)%2==e:
                require(sum(row.get(k,0) for row,k in zip(w,(x,y,x+y,x-y)))>=unit,"cell")
        require(2*sum(sum(row.values()) for row in w)<unit*(bound+1),"total")
        require(a==b or a%2==0 or b%2==0,"reflection")
    for q in range(2,12):
        A,B = (6,5) if q==2 else (8,7)
        cap = {2:(3,4),3:(5,6),4:(6,8),5:(8,9),6:(10,10),7:(12,12),
               8:(13,14),9:(15,15),10:(17,17),11:(18,18)}
        short,long = cap[q]
        if q in (7,9,10,11):
            require((q+1)*alpha < short+1,"square shortcut")
        require(2*B*short<=3*A*q and 2*B*long<=3*A*q+2*A,"singletons")
        require(2*B*(q+1)-A<=2*A*q,"pairs")
    require(91*alpha<144,"large q")
    require(88*alpha/(45*alpha+44)<K(1207064)/1000000,"arc coefficient")
    print("PASS six price sheets, block bounds and monochromatic coefficient")


def limit():
    A,B = solve()
    require(sum(cell(A,B,i) for i in product(range(4),repeat=4))==31,"dual")
    a,b = 4*inspect(B,Bknots),4*inspect(A,Aknots)
    require(a+b==alpha,"integral")
    half = K(1)/2
    c = K()
    for i,poly in enumerate(A):
        s,t = max(half,Aknots[i]),Aknots[i+1]
        if t>s:
            c += 4*(t-s)*(value(poly,s)+4*value(poly,(s+t)/2)+value(poly,t))/6
    require(2*c>b and alpha+2*b-4*c>K(627)/10000,"deficit")
    require(Aknots[1]<half<Aknots[2] and
            2*value(A[1],half)<K(638)/1000,"diagonal boundary")
    require(value(B[0],K())<K(395)/1000 and value(A[0],K())==0,"endpoints")
    for data,knots,is_axial in [(B,Bknots,True),(A,Aknots,False)]:
        last = None
        neg = K()
        for (x,y,_),l,r in zip(data,knots,knots[1:]):
            left,right = 2*x*l+y,2*x*r+y
            if last is not None:
                require(last<=left,"upward jump")
            if is_axial:
                require(-1<=left<=right<=0,"axial slopes")
            else:
                require(0<=right<=left,"diagonal slopes")
                neg += 2*(left-right)
            last = right
        require(last==0 and neg<K(3328)/1000,"central derivative and variation")
    def ration(t):
        return (alpha-K(627)/450000+K(2552)/(45000*t)
                +(K(832)/1000+K(2832)/45000)/(t*t))
    require(K(627)/10000>K(2552)/53000+K(2832)/(1000*53**2),"monotonicity")
    require(ration(53)<K(1576819)/1000000<alpha,"53 periods")
    require(ration(62)<K(1576578)/1000000,"62 periods")
    print("PASS four prices, curvature and thresholds 53, 62")
    C = upper(144)
    require(F(1576578,1000000)<C==F(2270285001961,1440000000000)<F(157659,100000),
            "eight-direction bound")
    print("PASS conic comparison")


if __name__=="__main__":
    constants()
    moments()
    rectangles()
    limit()
