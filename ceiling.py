"""A rational obstruction for ordered masses. Standard-library Python 3.10+."""
from fractions import Fraction as Q
from math import comb, lcm, isqrt
from pathlib import Path
import sys

def power(row):
    # Convert sum row[i] T_{2i}(x) to powers, preserving the common denominator.
    n = 2 * (len(row) - 1)
    a, b = [1]+[0]*n, [0, 1]+[0]*(n-1)
    z = [row[0]]+[0]*n
    for r in range(2,n+1):
        a, b = b, [p-q for p,q in zip([0]+[2*t for t in b[:-1]],a)]
        if r%2 == 0:
            z = [p+row[r//2]*q for p,q in zip(z,b)]
    return z

def projection(rows, scale):
    n, J = len(rows[0])-1, len(rows)
    P = [[Q(0) for i in range(n+1)] for j in range(n+1)]
    for j, row in enumerate(rows):
        # Integral s^l ds on [j/(2J),(j+1)/(2J)].
        moment = [Q((j+1)**(l+1)-j**(l+1), (2*J)**(l+1)*(l+1)) for l in range(n+1)]
        for r in range(0,n+1,2):
            # Signs remove odd exponents. Average the two coordinate orders.
            for i in range(0,r+1,2):
                h = r-i
                c = sum((-1)**l*comb(h,l)*moment[i+l] for l in range(h+1))
                a = Q(row[r]*comb(r,i),2*scale)*c
                P[i][h] += a
                P[h][i] += a
    residual = sum(abs(u) for row in P[1:] for u in row[1:])
    q = P[0][:]
    q[0] /= 2
    return q, residual

def bernstein(poly, den):
    n = len(poly)-1
    D = lcm(*(comb(n,r) for r in range(n+1)))
    x = [poly[r]*(D//comb(n,r)) for r in range(n+1)]
    return [sum(comb(i,r)*x[r] for r in range(i+1)) for i in range(n+1)], den*D

def refine(b, steps):
    # Midpoint subdivision, with a factor 2^n on the new denominator.
    if steps == 0:
        yield b
        return
    n = len(b)-1
    l, r = [], []
    for i in range(n+1):
        l.append(b[0] << (n-i))
        r.append(b[-1] << (n-i))
        b = [x+y for x,y in zip(b,b[1:])]
    yield from refine(l,steps-1)
    yield from refine(r[::-1],steps-1)

def convex_integral(poly, den, depth, exponent3):
    # Integrate a convex function of a polynomial using its Bernstein controls.
    b, d = bernstein(poly,den)
    n = len(b)-1
    d <<= n*depth
    Z = 10**12 if exponent3 else 1
    total = 0
    for controls in refine(b,depth):
        for a in controls:
            if a>0:
                if exponent3:
                    # isqrt(floor(Z^2 a/d)) + 1 >= Z sqrt(a/d).
                    total += a*(isqrt((Z*Z*a)//d)+1)
                else:
                    total += a
    return Q(total,d*Z*(n+1)*(1<<depth))

def up(x):
    return Q(-(-x.numerator*10**12//x.denominator),10**12)

def verify(path,depth=8):
    raw = [int(a) for a in Path(path).read_bytes().split()]
    d, J, S, z = raw[:4]
    if min(d,J,S)<1 or len(raw)!=4+J*(d+1):
        raise ValueError("input dimensions")
    rows = [power(raw[i:i+d+1]) for i in range(4,len(raw),d+1)]
    q, error = projection(rows,S)
    r = [-x for x in q]
    r[0] += Q(z,S)
    den = lcm(*(a.denominator for a in r))
    H = up(convex_integral([int(x*den) for x in r],den,depth,False))
    G = up(sum(convex_integral(row,S,depth,True) for row in rows)/(2*J))
    E = up(error)
    print("mixed term <=",E)
    print("marginal penalty <=",H)
    print("positive 3/2 power integral <=",G)
    # The classical strict upper bound pi < 355/113 suffices.
    M = Q(18668,10000)
    L = 2*Q(z,S) - 4*H/M - E
    gap = 4*M*M*L**3 - (Q(355,113)*G)**2
    print("potential >=",L)
    print("gap >",int(gap*10**12)-1,"/ 10^12")
    if L <= 0 or gap <= 0:
        raise ValueError("insufficient separation")
    print("PASS mass limsup <",M)

if __name__=="__main__":
    verify(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 8)
