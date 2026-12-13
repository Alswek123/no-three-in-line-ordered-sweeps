"""Projection proof at higher degree. Same file convention as ceiling.py."""
from ceiling import power, convex_integral, up
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path
import sys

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
    # Expand the full mixed remainder in the tensor Chebyshev basis.
    # X^(2i) = sum_{j=0}^i (2-[j=0])*binom(2i,i-j)*T_(2j)(X)/4^i.
    mixed=[[Q(0) for j in range(n//2+1)] for i in range(n//2+1)]
    for i in range(1,n//2):
        for j in range(1,n//2+1-i):
            p=P[2*i][2*j]/(4**(i+j))
            for u in range(i+1):
                t=p*(2-int(u==0))*comb(2*i,i-u)
                for v in range(j+1):
                    mixed[u][v]+=t*(2-int(v==0))*comb(2*j,j-v)
    residual=sum(abs(t) for row in mixed for t in row)
    q = P[0][:]
    q[0] /= 2
    return q, residual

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
    M = Q(186671,100000)
    L = 2*Q(z,S) - 4*H/M - E
    gap = 4*M*M*L**3 - (Q(355,113)*G)**2
    print("potential >=",L)
    print("gap >",int(gap*10**12)-1,"/ 10^12")
    if L <= 0 or gap <= 0:
        raise ValueError("insufficient separation")
    print("PASS mass limsup <",M)

if __name__=="__main__":
    verify(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 8)
