"""Direct incidence tests for the paper. Python 3.10+, no dependencies."""
from collections import Counter
from itertools import product
from math import comb, isqrt


def field(p, d):
    """Base-p encoding, using the first monic irreducible of degree d."""
    assert p >= 3 and all(p % a for a in range(2, isqrt(p) + 1))
    q = p ** d
    if d == 1:
        return (lambda x, y: (x - y) % p), (lambda x, y: x * y % p)

    def reduce_mod(v, f):
        r = list(v)
        while len(r) >= len(f):
            k = r.pop()
            for j in range(1, len(f)):
                r[-j] = (r[-j] - k * f[-1-j]) % p
        return r

    def monic(n):
        for coeff in product(range(p), repeat=n):
            yield coeff + (1,)

    factors = [f for n in range(1, d // 2 + 1) for f in monic(n)]
    modulus = next(f for f in monic(d) if all(any(reduce_mod(f, g)) for g in factors))
    vec = [[x // p**j % p for j in range(d)] for x in range(q)]

    def code(v):
        return sum(a * p**j for j, a in enumerate(v))

    def minus(x, y):
        return code((a-b) % p for a, b in zip(vec[x], vec[y]))

    def times(x, y):
        w = [0] * (2*d-1)
        for i, a in enumerate(vec[x]):
            for j, b in enumerate(vec[y]):
                w[i+j] = (w[i+j] + a*b) % p
        return code(reduce_mod(w, modulus))

    sub = [[minus(x, y) for y in range(q)] for x in range(q)]
    mul = [[times(x, y) for y in range(q)] for x in range(q)]
    assert all(len(set(row)) == q for row in sub + mul[1:])
    return (lambda x, y: sub[x][y]), (lambda x, y: mul[x][y])


def test(p, d, a):
    sub, mul = field(p, d)
    q = p ** d
    elements = range(q)
    sq = [mul(x, x) for x in elements]
    squares = set(sq)
    # The chord of two offset points misses y = x^2 exactly when
    # (x-y)^2 - 4 is nonsquare. This only chooses test cases.
    choices = []
    for x in elements:
        if all(sub(sq[sub(x, y)], 4 % p) not in squares for y in choices):
            choices.append(x)
            if len(choices) == a:
                break
    assert len(choices) == a
    finite = list(enumerate(sq)) + [(x, sub(sq[x], 1)) for x in choices]
    assert len(set(finite)) == q+a
    # The only point at infinity is the vertical point. Count each
    # projective line directly, including the line at infinity.
    hist = Counter([1])
    vertical = Counter(x for x, y in finite)
    hist.update(1 + vertical[x] for x in elements)
    empty = None
    for m in elements:
        block = [0] * q
        for x, y in finite:
            block[sub(y, mul(m, x))] += 1
        if empty is None and 0 in block:
            empty = (m, block.index(0))
        hist.update(block)
    M = q+1+a
    assert sum(hist.values()) == q*q+q+1
    assert sum(j*c for j, c in hist.items()) == M*(q+1)
    assert sum(comb(j, 2)*c for j, c in hist.items()) == comb(M, 2)
    odd = sum(c for j, c in hist.items() if j % 2)
    triples = sum(comb(j, 3)*c for j, c in hist.items())
    assert odd == (a+1)*(q+1)-a*(a+3)
    assert 2*triples == a*(q-1)
    assert max(hist) == 3
    assert 2*hist[0] == (q-a)*(q-a-1) + 2*triples
    # Switch to a genuinely affine chart, (x:y:z) -> (x:z:y-mx-bz).
    m, b = empty
    inv = {x: next(y for y in elements if mul(x, y) == 1) for x in elements if x}
    plane = [(0, 0)]
    for x, y in finite:
        z = inv[sub(sub(y, mul(m, x)), b)]
        plane.append((mul(x, z), z))
    assert len(set(plane)) == M
    counts = Counter()
    for direction in [None, *elements]:
        block = [0] * q
        for x, y in plane:
            block[x if direction is None else sub(y, mul(direction, x))] += 1
        counts.update(block)
    counts[0] += 1
    assert hist == counts
    assert a == 1 or (34*a*a+52*a+21 <= q and (a-1)*2**a < q)
    print(f'q={q:4}  a={a}  odd={odd:4}  triples={triples:4}  empty={hist[0]:6}'
          f'  parameters={choices}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    for case in [(3, 1, 1), (5, 1, 1), (7, 1, 1), (3, 2, 1),
                 (263, 1, 2), (7, 3, 2), (487, 1, 3), (3, 6, 3),
                 (787, 1, 4), (1151, 1, 5)]:
        test(*case)
    print('PASS direct projective and affine line counts')
