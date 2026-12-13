"""Exact checker for every primitive projection of a symmetric step density."""
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import sys

from verify import parameters


def window(seq, width):
    result = []
    cur = 0
    for j, value in enumerate(seq):
        cur += value
        if j >= width:
            cur -= seq[j-width]
        result.append(cur)
    return result


def check(path):
    header, *lines = Path(path).read_text(encoding='ascii').splitlines()
    n, den = map(int, header.split())
    entries = dict(tuple(map(int, ln.split())) for ln in lines)
    if n <= 0 or den <= 0 or len(entries) != len(lines):
        raise ValueError('bad header or duplicate key')
    m = 2*n
    row, diag, total = parameters(n, entries)
    if row > 2*m*den or diag > m*den:
        raise ValueError('axis or diagonal')
    mass = Fraction(total, den*m*m)
    print('mass', mass, float(mass))
    cells = []
    for k, w in entries.items():
        i = (isqrt(8*k+1)-1)//2
        j = k - i*(i+1)//2
        for a, b in {(i, j), (j, i)}:
            cells.extend((x,y,w) for x in (n+a, n-1-a) for y in (n+b, n-1-b))
    height = (max(entries.values())+den-1)//den
    print('height ceiling', height)
    top = (0, 0, 0)
    count = 0
    for a in range(2, height):
        for b in range(1, a):
            cap = 1 if (a+b)%2 == 0 else 2
            if gcd(a,b) != 1 or a*cap >= height:
                continue
            hist = [0]*((a+b)*m+1)
            for x,y,w in cells:
                hist[a*x+b*y] += w
            peak = max(window(window(hist, a), b))
            ratio = Fraction(peak, m*den*a*b*cap)
            if ratio > 1:
                raise ValueError(('projection', a, b, ratio, float(ratio)))
            top = max(top, (ratio,a,b))
            count += 1
    print('additional types', count, 'max fraction of cap', top, float(top[0]))
    if mass <= Fraction('1.5768198994'):
        raise ValueError('lower bound missed')


if __name__ == '__main__':
    check(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name('all.txt'))
