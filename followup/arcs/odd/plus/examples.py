"""Count all lines on the two constructions. Requires ../larger/examples.py."""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'larger'))
from examples import field


def check(p, degree):
    q = p**degree
    minus, mul = field(p, degree)
    plus = lambda a, b: minus(a, minus(0, b))
    z = range(q)
    inf = [(1, i, 0) for i in z] + [(0, 1, 0)]
    lines = [(a, b, 1) for a, b in product(z, z)] + inf

    def meets(r, s):
        return plus(mul(r[0], s[0]), plus(mul(r[1], s[1]), mul(r[2], s[2]))) == 0

    def profile(points):
        assert len(points) == q+3
        h = Counter(sum(meets(x, line) for x in points) for line in lines)
        assert sum(h.values()) == q*q+q+1
        assert sum(j * num for j, num in h.items()) == (q+1)*(q+3)
        assert sum(comb(j, 2) * num for j, num in h.items()) == comb(q+3, 2)
        return (sum(num for j, num in h.items() if j % 2),
                sum(comb(j, 3)*num for j, num in h.items()), h[0])

    conic = {(t, mul(t, t), 1) for t in z} | {(0, 1, 0)}
    tangent = [(minus(0, mul(2, t)), 1, mul(t, t)) for t in z] + [(0, 0, 1)]
    exterior = next(l for l in lines if not any(meets(x, l) for x in conic))
    candidates = [x for x in lines if meets(x, exterior) and sum(meets(x, l) for l in tangent) == 2]
    assert len(candidates) == (q+1)//2
    o, t, empty = profile(conic | set(candidates[:2]))
    assert o == 3*q-7 and t == q-1 and empty > 0
    print(f'q={q:3} conic with two points  odd={o:3}  triples={t:2}  empty={empty:4}')
    if q in (7, 9):
        H = {mul(t, t) for t in z} - {0}
        other = set(z) - {0} - {minus(0, t) for t in H}
        points = {(t, 0, 1) for t in H} | {(0, t, 1) for t in H}
        points |= {(1, t, 0) for t in other}
        if q == 7:
            points.add((0, 0, 1))
        o, t, _ = profile(points)
        assert o == q+3 and t > q-1
        print(f'q={q:3} three sides            odd={o:3}  triples={t:2}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    for p, d in [(3, 1), (5, 1), (7, 1), (3, 2), (11, 1), (13, 1), (17, 1),
                 (19, 1), (23, 1), (5, 2), (3, 3), (7, 2), (3, 4)]:
        check(p, d)
