"""Construct the four uniform laws at a rational half-width t. Exact radicals."""
from dataclasses import dataclass
from functools import total_ordering
from math import isqrt
from fractions import Fraction as Q
import sys
from octagon import make, params, check_slices
from triangles import vertices, weights


def field(d):
    n, m = isqrt(d.numerator), isqrt(d.denominator)
    if Q(n, m)**2 == d:
        return Q(n, m)

    @total_ordering
    @dataclass(frozen=True, eq=False)
    class Quad:
        a: Q
        b: Q = Q(0)

        @staticmethod
        def cast(x):
            return x if isinstance(x, Quad) else Quad(Q(x))

        def __neg__(self):
            return Quad(-self.a, -self.b)

        def __add__(self, x):
            x = self.cast(x)
            return Quad(self.a+x.a, self.b+x.b)

        __radd__ = __add__

        def __sub__(self, x):
            return self+(-self.cast(x))

        def __rsub__(self, x):
            return -self+x

        def __mul__(self, x):
            x = self.cast(x)
            return Quad(self.a*x.a+d*self.b*x.b, self.a*x.b+self.b*x.a)

        __rmul__ = __mul__

        def __truediv__(self, x):
            x = self.cast(x)
            delta = x.a*x.a-d*x.b*x.b
            return self*Quad(x.a/delta, -x.b/delta)

        def __rtruediv__(self, x):
            return self.cast(x)/self

        def __hash__(self):
            return hash((self.a, self.b)) if self.b else hash(self.a)

        def __eq__(self, x):
            if not isinstance(x, (Quad, Q, int)):
                return NotImplemented
            z = self-x
            return z.a == z.b == 0

        def __bool__(self):
            return self != 0

        def __lt__(self, x):
            z = self-x
            if z.a >= 0 and z.b >= 0:
                return False
            if z.a <= 0 and z.b <= 0:
                return True
            return (z.a*z.a > d*z.b*z.b) == (z.a < 0)

        def __str__(self):
            if not self.b:
                return str(self.a)
            return f'({self.a} + ({self.b}) sqrt({d}))'

    return Quad(Q(0), Q(1))


def four(t):
    t = Q(t)
    if not 0 < t < 2:
        raise ValueError('Use a rational half-width strictly between zero and two.')
    s = field(4-t*t)
    r = t/(2+s)
    assert params(r) == (t, s)
    check_slices(r)
    vs, q = make(r)
    print('PASS direct slices at t =', t, 'and s =', s, 'with', len(q), 'triangles')
    return vs, q


if __name__ == '__main__':
    if '--test' in sys.argv:
        for t in ['1/2', '1/9', '1', '6/5', '8/5', '7/4', '39/20', '1999/1000']:
            four(t)
    else:
        print('Three uniforms. Coordinates X,Y,Z, with radii 1,1,1/2')
        r = [Q(1), Q(1), Q(1, 2)]
        for i, p in enumerate(vertices(*r)):
            print(i, *p)
        for tri, w in sorted(weights(*r).items()):
            print(''.join(map(str, tri)), w)
        print('Four uniforms. Coordinates S,D. Recover X,Y as (S+D)/2,(S-D)/2.')
        vs, q = four(sys.argv[1] if len(sys.argv) > 1 else '1/2')
        for i, p in enumerate(vs):
            print(f'{i:X}', *p)
        for tri, w in sorted(q.items()):
            print(''.join(f'{i:X}' for i in tri), w)
