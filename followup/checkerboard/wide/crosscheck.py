"""Additional checks of the bounded witness and midpoint identities.

This reuses the parameters, input table and field implementation. It
encloses the small normals by interval subdivision and checks the middle
projections by direct slices rather than extrema of a quadratic sweep.
"""
from math import gcd
import universal as uv
from universal import Q, box, ceil
from solid import middle
from quadrature import bill, kappa, ell, jump
from check import alpha, p, h, m, g, c, d, e, f, K, require
from slices import density


def local():
    triangles = list(middle())
    # R, S, R+S are uniform on [-1,1], [-1,1], [-1/2,1/2].
    for a,b,k in ((1,0,2),(0,1,2),(1,1,1)):
        terms = [(tuple(a*x+b*y for x,y in tri),mass) for tri,mass in triangles]
        corners = sorted({z for knots,w in terms for z in knots})
        require(2*corners[0]==-k and 2*corners[-1]==k,'support')
        for i,j in zip(corners,corners[1:]):
            for l in (1,2,3):
                t = i+l*(j-i)/4
                total = sum(w*density(knots,t) for knots,w in terms)
                require(total*k==1,'middle marginal')
    print('PASS uniform middle R, S and R+S by exact slices',flush=True)
    # New coordinates for the pre-existing interval program are (1-x,y).
    return [(box(3*h*w/2)[1],[(box((1-p)/2-h*x),box((1-p)/2-h*y)) for x,y in tri])
            for tri,w in triangles]


def check_normals():
    table = uv.rows()+local()
    count = leaves = 0
    for a in range(2,16):
        for b in range(1,a):
            C = 1+(a+b)%2
            if gcd(a,b)!=1 or a*C>=16:
                continue
            # Omit all eight sphere contributions from the older generator.
            items = [z for z in uv.terms(a,b,table) if z[3] is not None]
            require(len(items)==1400,'expanded mixture')
            stack = [(0,ceil((a+b)*Q,2),items)]
            while stack:
                l,r,active = stack.pop()
                kept = [z for z in active if z[0]<=r and z[1]>=l]
                mass = sum(ceil(height*uv.estimate(l,r,cases),Q)
                           for _,_,height,cases in kept)
                if 10000*mass <= 9995*C*Q:
                    leaves += 1
                else:
                    t = (l+r)//2
                    require(l<t,('normal',a,b,l,r))
                    stack.extend([(l,t,kept),(t,r,kept)])
            count += 1
    require(count==35,'normal count')
    print('PASS',count,'normals by interval subdivision,',leaves,
          'leaves, fraction <= 0.9995',flush=True)


def kernel(t,r):
    # Return eta_r(t) and a mean-zero derivative primitive
    # whose derivative is eta_r - 1/3. All arguments belong to the cubic field.
    for i in range(r-2,r+2048,2):
        if i-1<=t<=i+1:
            z = t-i
            x = max(z,-z)
            w = ((1-x)*(1-x))
            q = x*(1-x)*(2-x)/3
            return w,q if z>=0 else -q
    raise ArithmeticError('test range')


def midpoint(n,colour):
    # Compute n times the midpoint error by integrating the curvature kernel
    # and summing all positive slope jumps on the positive half-interval.
    def curvature(lo,hi,r):
        return (hi-lo)/3+(kernel(n*hi,r)[1]-kernel(n*lo,r)[1])/n
    val = K()
    for r in (colour,colour+1-n):
        r %= 2
        val += 2*(curvature(K(),1-d,r)+curvature(1-c,1-p,r))
        for x,w in ((p,2*(ell-p)),(c,jump),(d,jump)):
            val -= w*kernel(n*(1-x),r)[0]
    r = (1-n)%2
    val -= 2*(curvature(1-g,1-f,r)+curvature(1-e,K(1),r))
    for x,w in ((e,h/2),(f,h/2),(g,ell-g)):
        val -= 2*w*kernel(n*(1-x),r)[0]
    return kappa*val


if __name__=='__main__':
    check_normals()
    count = 0
    for n in [*range(1,33),47,64,75,96,113,121,166,319,320,321,322,501,766]:
        for colour in (0,1):
            require(midpoint(n,colour)==n*(bill(n,colour)-alpha*n),('formula',n,colour))
            count += 1
    print('PASS',count,'exact curvature and direct-sum comparisons')
