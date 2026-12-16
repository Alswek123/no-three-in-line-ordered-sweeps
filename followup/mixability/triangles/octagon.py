"""Four uniform projections of a planar distribution, exact Python arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import prod, comb
from triangles import spline


def eval_poly(p, x):
    v = 0
    for c in reversed(p):          # data are low degree first
        v = v*x + c
    return v


# r = t/(2+s). Each row gives the orbit, numerator factors and denominator
# factors for the total probability of that orbit on 0 < r <= 1/7.
r0 = [0, 1]
rm = [-1, 1]
rp = [1, 1]
unit = [1, 0, 1]
a = [-4, 1]
b = [-1, 2]
c = [-1, -2, 1]
d = [-1, -5, 2]
small = [
    ('012', [r0, rm, rm, [9, -16, 9, 4]], [[2], a, rp, b, unit]),
    ('019', [[-8, -14, 79, -269, 569, 17, -131, 49, -5, 1]],
     [[12], a, rp, b, unit, c]),
    ('02A', [[-1], [-2, 1], rm, [-1, 2, 0, -2, 17, 4]],
     [[6], rp, b, unit, c]),
    ('067', [[-4], r0, r0, [1, 2, -6, -5, -7, 3]], [b, unit, c, d]),
    ('079', [[-1], r0, [1, 2], [39, 51, -170, 6, 43, -21, 4]],
     [[6], a, unit, c, d]),
    ('09B', [[-1], [-2, 1, 22, -25, -26, -9, -2, 1]], [[12], b, unit, c]),
    ('23A', [[-1, -1, 18, 2, -57, -21, -36, 16]], [[3], b, unit, c, d])
]


def params(r):
    if isinstance(r, (int, str)):
        r = Q(r)
    return 4*r/(1+r*r), 2*(1-r*r)/(1+r*r)


def polygon(t, s, extra):
    u, v, w = 2-s, 2-t, s/3
    vs = [(t, v), (t, -v), (u, -s), (-u, -s)]
    vs += [(-x, -y) for x, y in vs]
    if extra:
        vs += [(t, w), (-t, w), (t, -w), (-t, -w)]
    return vs


def masses(r, extra):
    if extra:
        def val(factors):
            return prod(eval_poly(p, r) for p in factors)
        return {I: val(p)/val(q) for I, p, q in small}
    t, s = params(r)
    assert s*t >= 1
    u, v, h = 2-s, 2-t, t+s-2
    return {'012': s*h/4, '067': t*h/4, '013': (t+u)*(2-t*s)/(4*t),
            '023': (s+v)*(2-t*s)/(4*s), '024': h*(1-1/(t*s))}


def make(r, extra=None):
    if isinstance(r, (int, str)):
        r = Q(r)
    assert 0 < r < 1
    t, s = params(r)
    if extra is None:
        if t > s:
            # Exchange S and D, i.e. negate Y.
            vs, w = make((1-r)/(1+r))
            return [(y, x) for x, y in vs], w
        extra = t*s < 1
    vs = polygon(t, s, extra)
    ps = masses(r, extra)
    w = {}
    for name, p in ps.items():
        for e, f in product((-1, 1), repeat=2):
            T = []
            for ch in name:
                x, y = vs[int(ch, 16)]
                T.append(vs.index((e*x, f*y)))
            T = tuple(sorted(T))
            assert T not in w
            if p:
                w[T] = p/4
    return vs, w


def coordinates(vs):
    return ([x for x, y in vs], [y for x, y in vs],
            [(x+y)/2 for x, y in vs], [(x-y)/2 for x, y in vs])


def check_slices(r, extra=None):
    vs, w = make(r, extra)
    assert sum(w.values()) == 1 and min(w.values()) > 0
    assert len(w) <= 28 and len(vs) <= 12
    for T in w:
        (x, y), (a, b), (p, q) = [vs[i] for i in T]
        assert (a-x)*(q-y) != (b-y)*(p-x)
    for g, R in zip(coordinates(vs), (*params(r), Q(1), Q(1))):
        assert min(g) == -R and max(g) == R
        for a, b, l, h in spline(g, w):
            assert l == h == 1/(2*R), (r, g, R, a, b, l, h)

def factor_sign(p):
    """The constant after removing initial powers dominates on 0 < r <= 1/7."""
    i = next(j for j, x in enumerate(p) if x)
    assert abs(p[i]) > sum(abs(p[j])*Q(1, 7)**(j-i) for j in range(i+1, len(p)))
    return 1 if p[i] > 0 else -1


def verify_panel():
    """Prove positivity and all needed rational function identities."""
    degrees = []
    for I, P, D in small:
        assert prod(factor_sign(p) for p in P+D) == 1
        degrees.append(tuple(sum(len(p)-1 for p in factors) for factors in [P, D]))
    # Clear the product of all seven denominators and (1+r^2)^9.
    cap = sum(y for x, y in degrees) + max(x-y for x, y in degrees) + 18
    assert cap == 64
    for j in range(1, cap+2):
        r = Q(j, 7*(cap+1))
        vs, w = make(r, True)
        # Every projected vertex has a numerator of degree <= 2 over 1+r^2.
        for g, R in zip(coordinates(vs), (*params(r), Q(1), Q(1))):
            moments = [Q(0)]*10
            for T, p in w.items():
                # Complete homogeneous polynomials in the three vertex values.
                h = [Q(1)]+[Q(0)]*9
                for i in T:
                    for k in range(1, 10):
                        h[k] += g[i]*h[k-1]
                for k in range(10):
                    moments[k] += p*h[k]/comb(k+2, 2)
            for k, m in enumerate(moments):
                assert m == (0 if k % 2 else R**k/(k+1))
    print('PASS positive factors through 1/7, degrees', degrees)
    print('PASS moments 0..9 for four projections, degree <=', cap,
          'at', cap+1, 'rational points')


if __name__ == '__main__':
    verify_panel()
    for r in [Q(j, 151) for j in range(1, 151)]+[Q(1, 7), Q(1, 3), Q(1, 10**6)]:
        check_slices(r)
    check_slices(Q(1, 7), True)
    print('PASS direct slice checks at 153 parameters plus the second rule at 1/7')
