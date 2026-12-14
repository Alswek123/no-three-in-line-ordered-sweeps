"""Exact lower bound for the uncapped cubic projection integral."""
from fractions import Fraction as Q
from math import comb, isqrt, lcm
from pathlib import Path
from hashlib import sha256
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ceiling import power, bernstein, refine


def lower_potential(rows, scale, knots):
    n, size = len(rows[0])-1, 2*knots[-1]
    factor = lcm(*range(1,n+2))
    # Integral of the coefficient of w^k times s^i, over all bins.
    # Denominator scale * factor * size^(n+1).
    moments = [[0]*(n+1) for _ in range(n+1)]
    for row, a, b in zip(rows, knots, knots[1:]):
        v = [(b**(i+1)-a**(i+1))*size**(n-i)*(factor//(i+1)) for i in range(n+1)]
        for k in range(0,n+1,2):
            for i in range(k+1):
                moments[k][i] += v[i]*row[k]
    # Expand the symmetric average using powers and convert both
    # coordinates to Chebyshev polynomials before taking absolute values.
    # x^k = 2^(-k) sum_j A[k,j] T_j(x) for even k.
    coeff = [[(2 if r else 1)*comb(k,(k-r)//2) for r in range(0,k+1,2)]
             for k in range(n+1)]
    acc = [[0]*(n//2+1) for _ in range(n//2+1)]
    for k in range(0,n+1,2):
        for i in range(0,k+1,2):
            h = k-i
            v = sum((-1)**r*comb(h,r)*moments[k][i+r] for r in range(h+1))
            v *= comb(k,i) << (n-k)
            for x, u in enumerate(coeff[h]):
                for y, w in enumerate(coeff[i]):
                    acc[x][y] += v*u*w
                    acc[y][x] += v*u*w
    c = acc[0][0]
    acc[0][0] = 0
    err = sum(sum(map(abs,row)) for row in acc)
    den = (scale * factor * size**(n+1)) << (n+1)
    return Q(c-err,den), Q(err,den)


def controls_upper(row, scale, depth):
    b, den = bernstein(row,scale)
    n = len(row)-1
    den <<= n*depth
    prec = 10**13
    total = 0
    for chunk in refine(b,depth):
        for w in chunk:
            if w > 0:
                total += w*(1+isqrt((prec**2*w)//den))
    return Q(total,den*prec*(n+1)*(1<<depth))


def check(file, depth):
    raw = Path(file).read_bytes().splitlines()
    d, j, e, scale = map(int,raw[0].split())
    rows = [list(map(int,s.split())) for s in raw[1:]]
    if min(d,j,e,scale) < 1 or len(rows) != j or any(len(a) != d+1 for a in rows):
        raise ValueError("dimensions")
    polys = [power(a) for a in rows]
    knots = [i**e for i in range(j+1)]
    p, error = lower_potential(polys,scale,knots)
    print("P lower x 10^12", p*10**12//1, "nonconstant norm <=",
          -(-error*10**14//1), "/ 10^14", flush=True)
    g = sum((b-a)*controls_upper(row,scale,depth)
            for row,a,b in zip(polys,knots,knots[1:]))/(2*knots[-1])
    if min(p,g) <= 0:
        raise ValueError("nonpositive test")
    value = 4*p**3/g**2
    print("G upper x 10^12", -(-g*10**12//1),
          "I lower x 10^10", value*10**10//1, flush=True)
    return value


if __name__ == "__main__":
    path = Path(__file__).with_suffix(".dat")
    digest = sha256(path.read_bytes().replace(b"\r\n",b"\n")).hexdigest()
    if digest != "ab5db86aec10d43e5089d17e184a01ee46050e18fd90fd2ab38dc744b963c3bc":
        raise ValueError("unexpected dual table")
    if check(path,9) <= Q(25820657,10**7):
        raise ValueError("insufficient projection bound")
    print("PASS I_* > 2.5820657")
