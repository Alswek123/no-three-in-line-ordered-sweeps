"""A constructive two-interval theorem. Python 3.9+, standard library.

All enclosures use integers. The two algebraic endpoints of the parameter
range are included by checking a slightly longer interval with rational ends.
See TwoBands.pdf for the projection argument and the contraction proof.
"""
from math import isqrt
from pathlib import Path

S = 10**27
UNIT = S // 100000


def require(ok, message):
    if not ok:
        raise ValueError(message)


def ceil(n, d):
    return -(-n // d)


class Ball:
    """(a + b z + e)/S, |z| <= 1 shared, |e| <= r separately."""
    __slots__ = ('a', 'b', 'r')

    def __init__(self, a, b=0, r=0):
        self.a, self.b, self.r = a, b, r

    def __neg__(self):
        return Ball(-self.a, -self.b, self.r)

    def __add__(self, y):
        return Ball(self.a+y.a, self.b+y.b, self.r+y.r)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        a, b, r = self.a, self.b, self.r
        c, d, h = y.a, y.b, y.r
        x, ex = divmod(a*c, S)
        v, ev = divmod(a*d+b*c, S)
        rem = abs(a)*h + abs(c)*r + (abs(b)+r)*(abs(d)+h)
        return Ball(x, v, ceil(ex+ev+rem, S))

    def recip(self):
        # Bound 1/x - l by (1 - x*l)/x, l affine.
        a, b, r = self.a, self.b, self.r
        h = abs(a)-abs(b)-r
        if h <= 0:
            raise ArithmeticError('possible zero divisor')
        c = S*S // a
        d = -c*b // a
        rem = abs(S*S-a*c) + abs(a*d+b*c) + abs(b*d) + r*(abs(c)+abs(d))
        return Ball(c, d, ceil(rem, h))

    def sqrt(self):
        # Bound sqrt(x) - l by (x - l*l)/(sqrt(x) + l).
        a, b, r = self.a, self.b, self.r
        if a <= abs(b)+r:
            raise ArithmeticError('possible nonpositive radicand')
        c = isqrt(S*a)
        d = S*b // (2*c)
        h = isqrt(S*(a-abs(b)-r)) + c-abs(d)
        if h <= 0:
            raise ArithmeticError('square root estimate')
        rem = abs(S*a-c*c) + abs(S*b-2*c*d) + d*d + S*r
        return Ball(c, d, ceil(rem, h))


def endpoints(l, h):
    require((l+h) % 2 == 0, 'parameter midpoint')
    t = Ball((l+h)//2, (h-l)//2)
    one, half = Ball(S), Ball(S//2)
    s = one-t
    d = (one + (Ball(12*S)*t*s).recip()).sqrt()
    u, v = half-s*d, half+t*d
    return (one, u-t, u+t, v-s, v+s)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def read(block):
    header, points, links = block.strip().splitlines()
    low, high, n = map(int, header.split())
    require(0 < low < high and n > 0, 'header')

    def parse(s):
        # k+X means k/n plus endpoint X, with X in A,B,C,D.
        if s[-1] not in 'ABCD':
            return (int(s), 0, 0, 0, 0)
        require(s[-2] in '+-', 'sign')
        a = [int(s[:-2]), 0, 0, 0, 0]
        a[1+'ABCD'.index(s[-1])] = n if s[-2]=='+' else -n
        return tuple(a)

    knots = []
    for p in points.split():
        x, y = map(parse, p.split(','))
        knots.append((x, y, add(x,y), sub(x,y)))
    edges = [tuple(ord(c)-65 for c in pair) for pair in links.split()]
    require({v for e in edges for v in e} == set(range(len(knots))), 'vertex labels')
    return low, high, n, knots, edges


def system(n, knots, edges):
    # Rows are signed jumps. Each segment contributes +1/d and -1/d,
    # d = oriented distance between projected endpoints (in units of 1/n).
    z = (0,)*5
    u, a, b, c, d = [tuple(n*int(i==j) for i in range(5)) for j in range(5)]
    ends = [(z,u), (z,u), (a,b,c,d)]
    targets = {(s,x): (-1)**j for s, band in enumerate(ends)
               for j, x in enumerate(band)}
    rows = sorted({(min(j,2),x) for v in knots for j,x in enumerate(v)})
    require(set(targets) <= set(rows), 'target knots')
    # The H jumps sum to zero on each connected component. Start
    # with A and take its entire component, using formal knot labels.
    pairs = [(knots[i][p],knots[j][p]) for i,j in edges for p in (2,3)]
    left = {a}
    while True:
        more = {x for pair in pairs if left.intersection(pair) for x in pair}
        if more <= left:
            break
        left |= more
    require(b in left and c not in left and d not in left, 'separate bands')
    fixed = sorted(x for k,x in rows if k==2 and x not in left
                   and not any(x[1:]) and n <= 4*x[0] and 2*x[0] <= 3*n)
    require(len(fixed) >= 2, 'two internal knots')
    omit = {(0,z), (1,z), (1,u), (2,a), (2,c), (2,d),
            (2,fixed[0]), (2,fixed[-1])}
    selected = [v for v in rows if v not in omit]
    require(len(selected) == len(edges) == len(rows)-8, 'square system')
    rhs = [targets.get(k,0) for k in selected]
    index = {v:i for i,v in enumerate(selected)}
    # Each column is a sum of four sparse differences.
    cols = []
    for i,j in edges:
        col = []
        for p in range(4):
            k = min(p,2)
            x,y = knots[i][p], knots[j][p]
            col.append((index.get((k,x)), index.get((k,y)), sub(y,x)))
        cols.append(col)
    return cols, rhs


def evaluate(x, e):
    return Ball(*(sum((abs(k) if j==2 else k)*getattr(y,key)
                      for k,y in zip(x,e))
                  for j,key in enumerate(('a','b','r'))))


def inverse(a):
    # Rounded preconditioner only. The inequalities below check it.
    n = len(a)
    rows = [r[:] + [S*int(i==j) for j in range(n)] for i,r in enumerate(a)]
    for j in range(n):
        p = max(range(j,n), key=lambda i: abs(rows[i][j]))
        rows[j], rows[p] = rows[p], rows[j]
        v = rows[j]
        v = rows[j] = [k*S//v[j] for k in v]
        for i, r in enumerate(rows):
            if i != j and r[j]:
                rows[i] = [x-r[j]*y//S for x,y in zip(r,v)]
    return [r[n:] for r in rows]


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def certify(cols, rhs, low, high):
    n = len(cols)
    knots = endpoints(low, high)
    # H's exterior positive endpoints straddle the two omitted constants.
    c, d = knots[3:]
    if 4*(c.a+abs(c.b)+c.r) >= S or 2*(d.a-abs(d.b)-d.r) <= 3*S:
        return False
    table = {}
    a = [[0]*n for _ in range(n)]
    for j,col in enumerate(cols):
        for x,y,v in col:
            if v not in table:
                table[v] = evaluate(v,knots).recip()
            if x is not None:
                a[x][j] += table[v].a
            if y is not None:
                a[y][j] -= table[v].a
    # C approximates the inverse of the square matrix A. The central
    # vector w = C rhs has scale S. Actual segment masses are w/n.
    C = inverse(a)
    w = [dot(r, rhs) for r in C]
    if min(w) <= 0:
        return False
    # M and f majorize |I-CA| and |(I-CA)w|, respectively.
    M, f = [], []
    for i, row in enumerate(C):
        p, q, r = [], [], []
        for j, col in enumerate(cols):
            u, v, e = (S*S if i==j else 0), 0, 0
            for x,y,key in col:
                factor = (row[x] if x is not None else 0) - (row[y] if y is not None else 0)
                d = table[key]
                u -= factor*d.a
                v -= factor*d.b
                e += abs(factor)*d.r
            p.append(u)
            q.append(v)
            r.append(e)
        M.append([abs(x)+abs(y)+z for x,y,z in zip(p,q,r)])
        f.append(abs(dot(p,w))+abs(dot(q,w))+dot(r,w))
    # Find 0 < rad < w with f + M rad < rad, all componentwise.
    rad = [0]*n
    for _ in range(40):
        g = [a+dot(row,rad) for row,a in zip(M,f)]
        if all(x < y*S*S for x,y in zip(g,rad)):
            return True
        rad = [101*x//(100*S*S)+1 for x in g]
        if any(x >= y for x,y in zip(rad,w)):
            return False
    return False


def count(cols, rhs, l, h, depth=0):
    try:
        if certify(cols, rhs, l, h):
            return 1
    except ArithmeticError:
        pass
    require(depth < 18, ('failed panel',l,h))
    m = (l+h)//2
    return count(cols,rhs,l,m,depth+1) + count(cols,rhs,m,h,depth+1)


def check():
    blocks = Path(__file__).with_name('bands.dat').read_text(encoding='ascii')
    prev, total, bound = 22570, 0, 0
    # t_low=(4-sqrt(7))/6 > .22570, t_high=(2+sqrt(13))/18 < .31143.
    require(4*S-6*prev*UNIT > 0 and (4*S-6*prev*UNIT)**2 > 7*S*S, 'low')
    for data in blocks.strip().split('\n\n'):
        low, high, n, knots, edges = read(data)
        require(low == prev, 'uncovered parameter')
        cols,rhs = system(n,knots,edges)
        panels = count(cols,rhs,low*UNIT,high*UNIT)
        total += panels
        bound = max(bound, len(edges))
        prev = high
        print('PASS',low,high,'/ 100000, grid',n,'vertices',len(knots),
              'segments',len(edges),'panels',panels,flush=True)
    require(18*prev*UNIT-2*S > 0 and (18*prev*UNIT-2*S)**2 > 13*S*S, 'high')
    print('PASS continuous cover, maximum',bound,'segments,',total,'panels')


if __name__ == '__main__':
    check()
