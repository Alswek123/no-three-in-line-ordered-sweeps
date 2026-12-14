"""Recheck the checkerboard mass obstruction with binomial tails and chords."""
from math import comb
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from second import cheby, cap


def check(path,N=32768):
    with open(path) as f:
        d,J,scale,a,b = map(int,f.readline().split())
        rows = [list(map(int,row.split())) for row in f if row.strip()]
    if len(rows)!=J+2 or any(len(row)!=d+1 for row in rows):
        raise ValueError("dimensions")
    polys = list(map(cheby,rows))
    A,D = polys[-2:]
    R = [[F(0) for _ in range(d+1)] for _ in range(d+1)]
    for k in range(d+1):
        r = 2*k
        def tail(t,j):
            return sum(comb(r+1,h)*j**h*(2*J-j)**(r+1-h) for h in range(2*t+1,r+2))
        for i in range(k+1):
            v = sum(p[k]*(tail(i,j+1)-tail(i,j)) for j,p in enumerate(polys[:J]))
            weight = F(v,2*(r+1)*(2*J)**(r+1)*scale)
            R[i][k-i] += weight
            R[k-i][i] += weight
            R[i][k-i] -= F(2*D[k]*comb(r,2*i),scale*4**k)
        R[k][0] -= F(A[k],scale)
        R[0][k] -= F(A[k],scale)

    # Tensor power coefficients suffice for this particular separation.
    err = sum(abs(x) for row in R for x in row)
    G = H = F(0)
    for i,(p,row) in enumerate(zip(polys,rows)):
        curvature = sum(abs(z)*(2*t)**4 for t,z in enumerate(row))
        if i<J:
            G += cap(p,scale,curvature,N,True)/(2*J)
        else:
            q = [-z for z in p]
            q[0] += a if i==J else b
            H += cap(q,scale,curvature,N,False)
    tol = F(1,10**10)
    e,g,h = [-(-value//tol)*tol for value in (err,G,H)]
    M = F(34,25)
    L = F(2*(a+b),scale)-4*h/M-e
    print('monomial error, cost, penalty',e,g,h)
    if L<=0 or 8*M**2*L**3 <= (F(355,113)*g)**2:
        raise ArithmeticError('insufficient separation')
    print('PASS second checkerboard mass obstruction',M)


if __name__=='__main__':
    check(Path(__file__).with_name('limit.dat'))
