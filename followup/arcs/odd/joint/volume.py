"""Check the coefficient by adding slices of the two original intervals."""
from fractions import Fraction as F
from math import sqrt


def constant():
    def first(x):
        return x-F(2, 3)*x**3+x**5/5

    def second(x):
        return F(9, 16)*x-x**3+F(4, 5)*x**5

    # At u^2=3/8 factor out u, which is sqrt(6)/4.
    u2 = F(3, 8)
    radical = (F(9, 16)-u2+F(4, 5)*u2**2)/32
    rational = (first(F(1))-first(F(1, 2))+second(F(1, 2)))/8
    assert (rational, radical) == (F(7, 192), F(3, 320))
    return float(rational)-float(radical)*sqrt(6)


def slice_sum(m):
    # Midpoints for u and alpha, interval endpoints scaled by 8m^2.
    total = 0
    for i in range(m//2, m):
        square = 2*(2*i+1)**2
        for j in range(m):
            a = 4*m*(2*j+1)
            if a < square:
                continue
            left, right = (3*square)//2, a+square//2
            lo = (a+square-2*m*m)//2
            hi = (a+3*square+2*m*m)//2
            assert right <= lo+a and hi-a <= left
            length = max(0, min(hi, right)-max(lo, left))
            assert length == min(a-square, square+2*m*m)
            total += length
    return F(total, 32*m**4)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    value = constant()
    print('Exact expression 7/192 - 3 sqrt(6)/320 =', format(value, '.12f'))
    for m in (16, 32, 64, 128, 256, 512, 1024, 2048):
        approx = float(slice_sum(m))
        print('grid', m, 'coefficient', format(approx, '.12f'),
              'absolute error', format(abs(approx-value), '.3e'))
    assert abs(approx-value) < 1.e-7
    print('PASS antiderivatives, neighboring shifts and midpoint sums')
