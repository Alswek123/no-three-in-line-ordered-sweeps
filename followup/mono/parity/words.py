"""A small example, integer words and the deductions from the score bounds.

Python 3.10+, standard library only. No angular integration in this program.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from math import gcd

EXAMPLE = [(0, 0), (0, 4), (3, 1), (6, 6), (11, 7), (13, 9),
           (21, 7), (27, 13), (33, 13), (39, 27)]


def require(flag, text):
    if not flag:
        raise ValueError(text)


def add(p, v, k):
    return p[0]+k*v[0], p[1]+k*v[1]


def orient(j, a, b):
    a = a if j % 2 == 0 else -a
    return (b, a) if j % 4 < 2 else (a, b)


def pack(t):
    """Three distinct collinear integer sites in a nonbasic direction."""
    x, y = t[-1][0]-t[0][0], t[-1][1]-t[0][1]
    axis = int(abs(x) < abs(y))
    p, m, z = sorted(t, key=lambda v: v[axis])
    x, y = z[0]-p[0], z[1]-p[1]
    s = gcd(x, y)
    v = x//s, y//s
    b, a = sorted(map(abs, v), reverse=True)
    j = 2*axis + int(min(v) < 0)
    require(0 < a < b and v == orient(j, a, b), 'nonbasic orientation')
    l = gcd(m[0]-p[0], m[1]-p[1])
    k = gcd(l, s)
    r, d = min(l, s-l)//k, s//k
    require(0 < l < s and add(p, v, l) == m, 'collinearity')
    j += 4 * (l > s-l)
    # Mode 0..7 has the direction first. Mode 8..15 has the gap first.
    if b >= d:
        return (p, m, z), (a, b), (j, k*r-1, k*d-1)
    return (p, m, z), (r, d), (j+8, k*a-1, k*b-1)


def unpack(anchor, main, word):
    i, j = divmod(word[0], 16)
    other = word[1]+1, word[2]+1
    (a, b), (r, d) = (main, other) if j < 8 else (other, main)
    v = orient(j, a, b)
    offs = (0, r if j % 8 < 4 else d-r, d)
    return tuple(add(anchor, v, t-offs[i]) for t in offs)


def check(t, n):
    seq, main, short = pack(t)
    require(set(t) == set(seq), 'ordering')
    require(gcd(*main) == 1 and 0 < main[0] <= main[1] < n, 'reduced')
    for i in range(3):
        tag = short[0]+16*i, short[1], short[2]
        require(0 <= tag[0] < 48 and 0 <= tag[1] <= tag[2] < n//main[1],
                'word size')
        require(unpack(seq[i], main, tag) == seq, 'word recovery')
    return Q(*main), Q(short[1]+1, short[2]+1), short[0] // 8


def demo():
    n = 40
    L = n.bit_length()
    require(len(set(EXAMPLE)) == 10 and
            all(0 <= x < n and 0 <= y < n and (x+y) % 2 == 0
                for x, y in EXAMPLE), 'sites')
    rows = []
    for p, m, z in combinations(EXAMPLE, 3):
        if (m[0]-p[0])*(z[1]-p[1]) == (m[1]-p[1])*(z[0]-p[0]):
            T = p, m, z
            rows.append((*check(T, n), T))
    require(len(rows) == 4, 'unexpected triples')
    for x, y, gap, T in rows:
        require(y == Q(1, 3) and abs(x-y) > Q(1, L**2), 'self test')
        for u, v, _, U in rows:
            if T == U:
                continue
            shared = len(set(T) & set(U))
            require(shared <= 1, 'four on one line')
            radius = Q(1, L**3 * (n if not shared else 1))
            require(min(abs(x-u), abs(x-v)) > radius, 'pair test')
        print(T, 'gap' if gap else 'direction', x, 'other', y)
    print('PASS 120 triples examined, 4 collinear, spacing verified')


def audit(n):
    count = 0
    modes = set()
    for b in range(2, (n+1)//2):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            for j in range(4):
                v = orient(j, a, b)
                for total in range(2, (n-1)//b + 1):
                    p = tuple(max(0, -total*x) for x in v)
                    for r in range(1, total):
                        T = p, add(p, v, r), add(p, v, total)
                        x, y, kind = check(T, n)
                        u, w = Q(a, b), Q(min(r, total-r), total)
                        require((x, y) == ((w, u) if kind else (u, w)), 'labels')
                        require(x.denominator >= y.denominator, 'main denominator')
                        modes.add(pack(T)[2][0])
                        count += 1
    print('PASS', count, 'oriented shapes,', len(modes), 'modes,',
          3*count, 'anchor decodings at side', n)


def arithmetic():
    pi = Q(3141592, 10**6)  # lower bound, checked by verify.py
    eta = Q(1, 10**8)
    risk = 6/pi**2 * (Q(1000, 608) + 1800*3*eta)
    require(risk < Q(999914, 10**6) < 1-Q(8, 10**5)-Q(5, 10**6), 'risk')
    require(0 < Q(7, 10**5) < Q(8, 10**5), 'sampling exponents')
    require(Q(49995, 10000)/5 < 1-Q(8, 10**5)-Q(5, 10**6), 'wide band')
    require((192+384*192*3+384*192)*9 == 2655936, 'finite loss')
    print('PASS three height ranges, risk coefficient at most', risk)
    print('PASS finite deletion constant and wider band arithmetic')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--side', type=int, default=180)
    args = parser.parse_args()
    arithmetic()
    demo()
    audit(args.side)
