"""Recheck the reduced values, and optionally the finite board lower bounds.

Usage with the standard library only:
    python -B -S verify.py
    python -B -S verify.py --boards <folder of archived JSON witnesses>
"""
import argparse
import json
from pathlib import Path
from math import gcd
from calc import Q, allowed, dot, lcm, require, size, solve, table

here = Path(__file__).parent


def prices(n, e, x):
    den = lcm(*(v.denominator for v in x))
    coeff = tuple(int(v*den) for v in x)
    def price(k,j):
        s = 1-2*((n-1+j)//2 % 2) if k == 2 else 1
        t = table(size(n,e),k,s)
        def at(option):
            c,b,a = t[option]
            return dot(c+j*b+(j*j)*a,coeff)
        return max(at(z) for z in allowed(n,k,j))
    P = {j:price(0,abs(j)) for j in range(1-n+e,n,2)}
    Q0 = {j:price(1,abs(j)) for j in range(1-n,n) if j%2 == e}
    H = [price(2,abs(2*i+1-n)) for i in range(n)]
    uncovered = 0
    for i in range(n):
        for j in range((e-i)%2,n,2):
            uncovered += int(P[i+j+1-n]+Q0[i-j]+H[i]+H[j] < den)
    v = Q(2*(sum(P.values())+sum(Q0.values())+2*sum(H)),den)
    return v, uncovered


def packing(path,n,e):
    obj = json.loads((path/f'{n}-{e}.json').read_text(encoding='ascii'))
    require((n,e) == (obj['n'],obj['e']),'identity')
    P = obj['points']
    den = obj['pointsDen']
    require(type(den) is int and den > 0,'denominator')
    sites = set()
    for i,j,x in P:
        require(all(type(t) is int for t in (i,j,x)), 'integers')
        require(0 <= i < n and 0 <= j < n and (i+j)%2 == e, 'site')
        require(0 < x <= den and (i,j) not in sites, 'site cap')
        sites.add((i,j))
    for i,j,v in P:
        slopes = {}
        for u,w,b in P:
            if (u,w) == (i,j):
                continue
            r,s = u-i,w-j
            k = gcd(r,s)
            if r < 0 or (r == 0 and s < 0):
                k = -k
            key = r//k,s//k
            slopes[key] = slopes.get(key,0)+b
        require(max(slopes.values(),default=0)+v <= 2*den, 'line cap')
    return Q(sum(t[2] for t in P),den)

def run(folder):
    tested = 0
    rows = (here/'values.txt').read_text(encoding='ascii').splitlines()
    expected = [(n,e) for n in range(36,146) for e in range(1+n%2)]
    for (n,e),row in zip(expected,rows,strict=True):
        N,E,rational = row.split()
        require((int(N),int(E)) == (n,e), 'coverage')
        value,x,z,_ = solve(n,e)
        require(value == Q(rational), 'reduced value')
        actual, holes = prices(n,e,x)
        require(actual == value and holes == 0, 'board cover')
        if folder is not None:
            require(packing(folder,n,e) == value,'all-lines lower bound')
        tested += 1
    print('PASS',tested,'representatives on sides 36 through 145')
    print('PASS exact reduced objectives and four-direction covers at every site')
    if folder is not None:
        print('PASS matching all-lines packings including the unit site cap')
    else:
        print('The optional --boards check of lower bounds was not requested.')
    value, _, _, _ = solve(35,1)
    require(value-Q(52,13805) == Q(13836, 251), 'small exception')
    print('PASS side 35 colour 1, reduced minus archived four-direction value 52/13805')
    for n in (10**6,10**12+1,10**25+3):
        for e in range(1+n%2):
            value, _, _, _ = solve(n,e)
            print('PASS reduced formula only', n, e, value)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--boards',type=Path,help='directory of archived packing JSON files')
    run(cli.parse_args().boards)
