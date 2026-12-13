"""Recheck the upper cover of Prellberg, arXiv:2605.09215, Section 4.2."""
from itertools import combinations, product
from algebra import K
from check import p,c,d,e,f,g,alpha,constants,require

Z,U = K(), K(1)
Aknots = (Z,p,c,d,U)
Bknots = (Z,e,f,g,U)


def value(poly,x):
    a,b,c0 = poly
    return (a*x+b)*x+c0


def make(k,r):
    # Curvature k and slope coefficient r. Continuity fixes the other terms.
    slope = -(k*(e+f)/2+r)
    first = (-k,-2*r,k*p*p+2*r*p)
    line = (Z,slope,value(first,c)-slope*c)
    last = (-k,2*k,value(line,d)+k*d*d-2*k*d)
    quad = (k/2,r,-k*g*g/2-r*g)
    chord = (Z,-slope,value(quad,e)+slope*e)
    null = (Z,Z,Z)
    return (null,first,line,last),(quad,chord,quad,null)


def contact(k,r):
    A,B = make(k,r)
    return (value(A[1],p)+value(A[3],U)+2*value(B[0],p),
            2*value(A[2],(1+p)/2)+value(B[1],p))


def solve():
    # The first equation uses polynomial continuation of the Q pieces.
    a,b = contact(U,Z)
    s,t = contact(Z,U)
    det = a*t-b*s
    return make((t-s)/det,(a-b)/det)


def inspect(polys,knots):
    cost = Z
    for j,poly in enumerate(polys):
        lo,hi = knots[j:j+2]
        a,b,k = poly
        if j:
            require(value(polys[j-1],lo)==value(poly,lo),'continuity')
        pts = [lo,hi]
        if a != 0:
            t = -b/(2*a)
            if lo < t < hi:
                pts.append(t)
        require(min(value(poly,z) for z in pts) >= 0,'nonnegative price')
        cost += (hi-lo)*(value(poly,lo)+4*value(poly,(lo+hi)/2)+value(poly,hi))/6
    return cost


def evaluate(A,B,idx,x,y):
    i,j,k,l = idx
    return (value(A[i],x)+value(A[j],1-y)
            +value(B[k],x+y)+value(B[l],x-y)-1)


def cell(A,B,idx):
    # Each halfspace is represented by a*x+b*y <= c0.
    walls = [(Z,-U,Z),(-U,U,Z),(U,U,U)]
    for (a,b,k),cuts,i in zip([(U,Z,Z),(Z,-U,U),(U,U,Z),(U,-U,Z)],
                               (Aknots,Aknots,Bknots,Bknots),idx):
        walls.extend([(a,b,cuts[i+1]-k),(-a,-b,k-cuts[i])])

    def inside(x,y):
        return all(l*x+r*y <= s for l,r,s in walls)

    pts = set()
    for (a,b,h),(u,v,k) in combinations(walls,2):
        t = a*v-b*u
        if t == 0:
            continue
        x,y = (h*v-b*k)/t,(a*k-h*u)/t
        if inside(x,y):
            pts.add((x,y))
    if not pts:
        return False

    def F(x,y):
        return evaluate(A,B,idx,x,y)

    for x,y in pts:
        require(F(x,y)>=0,('vertex',idx))
    for (x,y),(u,v) in combinations(pts,2):
        C,E,H = F(x,y),F(u,v),F((x+u)/2,(y+v)/2)
        a = 2*(C+E-2*H)
        b = E-C-a
        if a > 0 and -2*a < b < 0:
            require(4*a*C-b*b>=0,('segment',idx))

    # Recover the Hessian and linear term of the unrestricted quadratic.
    base = F(Z,Z)
    X = (F(U,Z)-F(-U,Z))/2
    Y = (F(Z,U)-F(Z,-U))/2
    xx = F(U,Z)+F(-U,Z)-2*base
    yy = F(Z,U)+F(Z,-U)-2*base
    xy = F(U,U)-F(U,Z)-F(Z,U)+base
    det = xx*yy-xy*xy
    if det != 0:
        x,y = (xy*Y-yy*X)/det,(xy*X-xx*Y)/det
        if inside(x,y):
            require(F(x,y)>=0,('stationary',idx))
    return True


if __name__ == '__main__':
    constants()
    A,B = solve()
    cost = 4*(inspect(A,Aknots)+inspect(B,Bknots))
    require(cost == alpha,'upper cost')
    count = sum(cell(A,B,i) for i in product(range(4),repeat=4))
    print('PASS exact upper cost alpha, nonnegative continuous prices')
    print('PASS',count,'nonempty closed cells out of 256, including boundary contacts')
