"""Exact lower certificate for the four checkerboard projections. Standard library."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys


def parameters(n, entries):
    m = 2*n
    rows = [0]*m
    diag = [0]*(2*m-1)
    for k, w in entries.items():
        if not 0 <= k < n*(n+1)//2 or w <= 0:
            raise ValueError((k, w))
        a = (isqrt(8*k+1)-1)//2
        b = k - a*(a+1)//2
        for u, v in {(a, b), (b, a)}:
            for x in (n-1-u, n+u):
                for y in (n-1-v, n+v):
                    rows[x] += w
                    diag[x+y] += w
    return max(rows), max(diag), sum(rows)


def main(path):
    header, *lines = Path(path).read_text(encoding='ascii').splitlines()
    n, den = map(int, header.split())
    entries = dict(tuple(map(int, line.split())) for line in lines)
    if n <= 0 or den <= 0 or len(entries) != len(lines):
        raise ValueError('invalid header or duplicate key')
    m = 2*n
    rows, diag, total = parameters(n, entries)
    if rows > 2*m*den or diag > m*den:
        raise ValueError('excess projection density')
    mass = Fraction(total, m*m*den)
    print('side', m, 'orbits', len(entries))
    print('max row', rows, '<=', 2*m*den)
    print('max diagonal', diag, '<=', m*den)
    print('mass', mass, 'approximately', float(mass))
    if mass <= Fraction('1.5768225933'):
        raise ValueError('lower bound missed')


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name('witness.txt'))
