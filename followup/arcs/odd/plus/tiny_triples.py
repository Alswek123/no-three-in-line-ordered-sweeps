"""No set of q+3 points in PG(2,7) or PG(2,9) has fewer than q-1 triples.

At the proposed smaller counts all rich lines are triples. Two triples
intersect at a selected point, so normalize their four remaining points.
Also check the sole candidate profile with common minima in order nine.
Apply Python 3.10 or later, with no external packages.
"""
from itertools import combinations


def check(q, joint=False):
    if q == 7:
        def add(i, j):
            return (i+j) % 7

        def mul(i, j):
            return (i*j) % 7
    else:
        # Elements x+u*y with u^2 = -1 over the field of order three.
        assert q == 9

        def add(i, j):
            return (i%3+j%3) % 3 + 3*((i//3+j//3) % 3)

        def mul(i, j):
            x, y, a, b = i%3, i//3, j%3, j//3
            return (x*a-y*b) % 3 + 3*((x*b+y*a) % 3)

    pg = [(x, y, 1) for x in range(q) for y in range(q)]
    pg += [(1, y, 0) for y in range(q)] + [(0, 1, 0)]
    lines = []
    for x, y, z in pg:
        lines.append(sum(1 << i for i, (a, b, c) in enumerate(pg)
                         if add(add(mul(x, a), mul(y, b)), mul(z, c)) == 0))
    assert all(m.bit_count() == q+1 for m in lines)
    assert all((m & l).bit_count() == 1 for m, l in combinations(lines, 2))
    fixed = {(0, 0, 1), (1, 0, 0), (1, 0, 1), (0, 1, 0), (0, 1, 1)}
    # State is a triple of bitsets of lines with at least 1, 2, 3 points.
    one = two = three = 0
    for p in fixed:
        row = lines[pg.index(p)]
        one, two, three = one | row, two | (one & row), three | (two & row)
    assert three.bit_count() == 2
    visits = [0]*(q+4)
    chosen = []

    def solve(one, two, three, four, need, start):
        visits[need] += 1
        if not need:
            print('EXAMPLE', q, sorted(fixed) + [pg[x] for x in chosen])
            return True
        for i in range(start, len(pg)-need+1):
            if pg[i] in fixed:
                continue
            row = lines[i]
            more = three | (two & row)
            next_four = four | (row & three)
            if joint:
                if row & four or next_four.bit_count() > 1:
                    continue
                if more.bit_count() + next_four.bit_count() > 6:
                    continue
            elif next_four or more.bit_count() > q-2:
                continue
            chosen.append(i)
            if solve(one | row, two | (one & row), more, next_four, need-1, i+1):
                return True
            chosen.pop()
        return False

    if solve(one, two, three, 0, q-2, 0):
        raise ValueError('a feasible set was found')
    print('q', q, 'joint' if joint else 'triples', 'visits by number still to choose', visits[:q-1], flush=True)


for order in (7, 9):
    check(order)
check(9, joint=True)
