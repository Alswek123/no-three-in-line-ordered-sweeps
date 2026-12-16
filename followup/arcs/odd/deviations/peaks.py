"""Two integer searches for test inputs in prime order. Standard Python 3.10+."""
from math import isqrt, sqrt


def L(n, v):
    return n*v - (3*v*v + 1)//2


def U(n, v):
    return n*v - (v*v + 1)//2 - v


def by_size(q, w):
    """Exclude earlier sizes by the prime-order gap theorem in Transition."""
    n = (w+q-1)//q
    n += (w-n) % 4
    assert n >= 40000
    while n <= q:
        D = (n*q-w)//2
        assert D % 2 == 0
        v = n-1-isqrt((n-1)**2-2*D)
        if v:
            assert U(n, v-1) < D
        assert D <= U(n, v)
        if L(n, v) <= D:
            assert 3*v <= n and n+v <= q+4
            return n, v
        assert v*v <= n-4
        n += 4
    raise ArithmeticError('No candidate before q')


def by_distance(q, w):
    """Search the intervals for n(q-2v) instead, including both endpoints."""
    H = isqrt(q)
    assert 3*w > q*q and H > 30000
    best = q+1
    for v in range(H+1):
        side = q-2*v
        a = w-3*v*v-v % 2
        b = w-v*v-2*v-v % 2
        n = (a+side-1)//side
        n += (w-n) % 4
        if n*side <= b and 3*v <= n and n+v <= q+4 and n < best:
            best = n
    # L(n,v) is nondecreasing through v <= n/3, for every candidate n.
    # All larger v in that range would require a larger size.
    assert q*best-w < 2*L((w+q-1)//q, H)
    return best


def edge(q, scaled):
    """Use a cut lambda = scaled/20. Round d upward, then force a gap."""
    d = isqrt(scaled**2*q)//20+2
    d += (1-d) % 2
    v = isqrt(2*d)-6
    r = 2*d*v-v*v+v % 2+4
    assert r < 2*d*(v+2)-3*(v+2)**2+2*(v+2)+(v % 2)
    w = (q-d)*q + r
    assert w % 2 == 0 and 400*(q*q-w)**2 >= scaled**2*q**3
    return w


def interior(q):
    """Beta close to 1/3. Choose z just inside the gap in the lower example."""
    # w = 4i. For z=i/q, the limiting phase is 1/18 modulo 1/3.
    block = q//6
    return 4*(block*q+(q+9)//18)


def check():
    for q in (1000000007, 32416190071, 1099511627791):
        assert q % 2 and all(q % d for d in range(3, isqrt(q)+1, 2))
        print('q', q)
        for tag, w in [('bulk', interior(q)), ('2', edge(q, 40)),
                       ('2.10', edge(q, 42)), ('2.25', edge(q, 45))]:
            n, v = by_size(q, w)
            assert by_distance(q, w) == n
            E = (q*n-w)/q
            H = sqrt(q)
            if tag == 'bulk':
                predicted = 4*sqrt(6)/9*H
            else:
                x = float(tag)
                y = sqrt(x*x-2)
                predicted = 2*(x-y)*H+2*x*sqrt(2*x*H)/y
            print(tag, 'w', w, 'f', n, 'off', v, 'E/H', round(E/H, 7),
                  'E-expansion', round(E-predicted, 3))
    print('PASS 12 exact integer comparisons. Expansions are asymptotic.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    check()
