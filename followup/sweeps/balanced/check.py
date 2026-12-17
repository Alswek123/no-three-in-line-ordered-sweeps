"""Standalone cross-check of the finite law and the Lean table. No imports
from the pricing algorithm or its point representation are needed."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import re

here = Path(__file__).resolve().parent
D = 1600048
xy = [(0,0),(0,2),(0,4),(2,0),(2,2),(2,4),(4,0),(4,2),(4,4),(6,0)]
target = [900011,700021,900027,700021,600018,700021,800024,800024,700021,16]


def test(rows):
    assert len(rows)==11 and len({s for m,s in rows})==11
    assert all(m>0 and len(s) in (4,5) and all(0<=i<10 for i in s) for m,s in rows)
    assert sum(m for m,s in rows)==1
    assert sum(m for m,s in rows if len(s)==5)==Q(1,4)
    assert sum(target)==17*D//4
    for i,(x,y) in enumerate(xy):
        assert 0<=x<7 and 0<=y<7 and (x+y)%2==0
        assert sum(m for m,s in rows if i in s)==Q(target[i],D)
    for _,s in rows:
        for i,j,k in combinations(s,3):
            a,b = xy[i]
            c,d = xy[j]
            e,f = xy[k]
            assert a*d+c*f+e*b != b*c+d*e+f*a


def check():
    if not __debug__:
        raise RuntimeError('run without -O')
    data = (here/'law.tsv').read_text('ascii').splitlines()[1:]
    rows = [(Q(v),frozenset(map(int,sites.split()))) for v,sites in
            (line.split(chr(9)) for line in data)]
    test(rows)
    text = (here/'lean/BalanceExample.lean').read_text('utf-8')
    lean = [(Q(int(z),D),frozenset(map(int,loc.split(',')))) for z,loc in
            re.findall(r'\(([0-9]+), \{([0-9,]+)\}\)',text)]
    test(lean)
    assert lean==rows
    assert '['+','.join(map(str,target))+']' in text
    negative = [rows[:-1],[(rows[0][0],frozenset((0,1,2,4,5)))]+rows[1:],
                [(rows[0][0]+Q(1,D),rows[0][1]),(rows[1][0]-Q(1,D),rows[1][1])]+rows[2:]]
    for altered in negative:
        try:
            test(altered)
        except AssertionError:
            continue
        raise ArithmeticError('negative control accepted')
    print('PASS 11 weighted sets, exact marginals, sizes, colour, determinants, Lean table, three negative controls')


if __name__=='__main__':
    check()
