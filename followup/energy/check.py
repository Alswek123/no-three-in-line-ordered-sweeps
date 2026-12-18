"""Finite checks for A cardinality bound for primitive secant energy."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, gcd
from random import Random

if not __debug__:
    raise SystemExit("Run without -O")


def interpolation():
    vals = [
        (9,397,82,538,14028,53121246,44),
        (10,211,41,515,5256,8150316,150),
        (14,88,14,450,5160,628440,200),
    ]
    for r, n, z, theta, main, extra, prop in vals:
        lhs = n*(n+1)*(n+2)
        assert lhs - r*z*(z+1)*(3*n-2*z+2) == main > 0
        assert lhs - 2*r*z*(z+1)*(z-1) == extra > 0
        assert z*r*theta - 1000*n == prop > 0
        assert lhs == 6*sum((i+1)*(n-i) for i in range(n+1))
        assert z*(z+1)*(3*n-2*z+2) == 6*sum((i+1)*(n-i) for i in range(z))
        assert 2*z*(z+1)*(z-1) == 6*sum((i+1)*i for i in range(z))
        assert r >= comb(4,2)+3-1
        assert r-1-(r+1)*F(55,100)>0
        print("row", (r,n,z), "slacks", main, extra, F(prop,1000))
    assert 1-10*(1-F(9,10)) == 0  # t>9/20 is strict
    assert 1-11*F(88,1000) == F(4,125) > 0
    assert 1-15*F(65,1000) == F(1,40) > 0
    d = F(1,2)
    assert ((3*d+3)*(4*d+3)/2+2*d*d+3*d) == F(53,4) < 20
    for p in range(1,110):
        for j in range(1,p+1):
            n = comb(p+2,2)-comb(p-j+2,2)
            assert sum(min(i+1,j) for i in range(p+1)) == n
            deg = sum(i*min(i+1,j) for i in range(p+1))
            assert 6*deg == 3*j*p*(p+1)-j*(j-1)*(j-2)


def cross(x,y):
    return (x[0]*y[2]-x[2]*y[0], x[1]*y[2]-x[2]*y[1])


def G(x,y):
    return gcd(*cross(x,y))


def normalize(x,D,r,T):
    a,b,c = x
    assert c%D == 0
    v = c//D
    u,w = a-v*T[0], b-v*T[1]
    assert u%r == w%r == 0
    assert gcd(u//r,w//r,v) == 1
    return u//r,w//r,v


def normalization():
    pts = [p for p in product(range(-3,4),range(-3,4),range(1,9))
           if gcd(*p) == 1]
    count = nonunit = shared = 0
    for x in pts:
        prior = {}
        for y in pts:
            if x == y:
                continue
            g0 = G(x,y)
            for d in range(1,g0+1):
                if g0%d:
                    continue
                D = gcd(d,x[2])
                assert D == gcd(d,y[2])
                r = d//D
                T = tuple((a*pow(x[2]//D,-1,r))%r for a in x[:2])
                u,w = (normalize(z,D,r,T) for z in (x,y))
                g = g0//d
                assert cross(x,y) == tuple(d*a for a in cross(u,w))
                assert G(u,w) == g
                star = g//gcd(g,u[2])
                assert all((u[i]*w[j]-u[j]*w[i])%star == 0
                           for i,j in combinations(range(3),2))
                if d in prior:
                    assert G(y,prior[d])%d == 0
                    shared += 1
                prior[d] = y
                count += 1
                nonunit += star<g
    assert shared and nonunit
    print("normalization",count,"nonunit",nonunit,"recovery",shared)


def det(a):
    # Fraction-free elimination with pivoting.
    n = len(a)
    a = [list(row) for row in a]
    sign = prev = 1
    for j in range(n-1):
        k = next((i for i in range(j,n) if a[i][j]), None)
        if k is None:
            return 0
        if j != k:
            sign *= -1
            a[j],a[k] = a[k],a[j]
        pivot = a[j][j]
        for i in range(j+1,n):
            for t in range(j+1,n):
                w = a[i][t]*pivot - a[i][j]*a[j][t]
                assert w%prev == 0
                a[i][t] = w//prev
        prev = pivot
    return sign*a[-1][-1]


def test_determinants():
    rng = Random(55487)
    counts = countnz = 0
    for p,c,r,m in product([2,3,5,7,11,6,15],range(4),[1,2,3],range(2,9)):
        a = 2*c+r
        coords = [t*p**a for t in rng.sample(range(-29,30),m)]
        sites = [(x,x+x*x//(p**c)) for x in coords]
        assert all((y-x)*(p**c)==x**2 and (x%p**a,y%p**a)==(0,0)
                   for x,y in sites)
        mod = (p**r)**comb(m,2)
        for trial in range(4):
            powers = [(j,0) for j in range(m)] if trial==0 else [
                (rng.randrange(6),rng.randrange(6)) for _ in range(m)]
            d = det([[x**i*y**j for i,j in powers] for x,y in sites])
            assert d%mod==0
            if trial==0:
                expected = 1
                for x,y in combinations(coords,2):
                    expected *= y-x
                assert d == expected != 0
            counts += 1
            countnz += bool(d)
    print("determinants",counts,"nonzero",countnz)


if __name__ == "__main__":
    interpolation()
    normalization()
    test_determinants()
    print("PASS finite checks")
