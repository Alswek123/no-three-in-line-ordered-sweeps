"""Integrate the widths by extrema of two independent quadratics."""
from math import atan, fsum, log, pi, sqrt


def maximum(z, c):
    best = max(0., z+c)
    if c < 0 < z < -2*c:
        best = -z*z/(4*c)
    return best


def width(a, z):
    return maximum(z, a-.25) + maximum(-z, .75-a)


def direct(a, zs):
    # Transform the two half-lines to the unit interval.
    return fsum(factor*(width(a,z)**-2 + width(a,-z)**-2) for z,factor in zs)


def formula(a):
    r = max(0., .25-a, a-.75)
    return 6-4*r+2*sqrt(2*r)*atan(sqrt(2*r))


def estimate(m, n):
    zs = []
    for j in range(n):
        y = (j+.5)/n
        zs.append((y/(1-y), 1/(n*(1-y)**2)))
    worst = 0
    total = 0
    for i in range(m):
        a = (i+.5)/m
        value = direct(a, zs)
        worst = max(worst, abs(value-formula(a)))
        total += (2*a)**3*value
    return total/(m*pi*pi), worst


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    closed = (36047/3360 + 173/210*log(1.5) + 104*sqrt(2)/105*atan(1/sqrt(2)))/pi**2
    print('full-range closed form', '%.12f' % closed)
    for m, n in ((128, 512), (512, 2048), (1024, 4096)):
        value, worst = estimate(m, n)
        print(m, n, 'direct %.10f' % value, 'error %.3g' % abs(value-closed),
              'max width-integral error %.3g' % worst)
    assert abs(value-closed) < 1e-6 and worst < 1e-5
    print('PASS numerical agreement. This is a quadrature check.')
