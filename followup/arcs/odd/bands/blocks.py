"""Calculate f(W_j) in Theorems 2 and 10 and check the capacity example.
Run without arguments for tests, or give q d k j and optionally the characteristic.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt
import sys
from divisors import divisors, sigma, witness


def prime(n):
    return n >= 2 and all(n % a for a in range(2, isqrt(n)+1))


def L(d, k):
    return k*d - (3*k*k+1)//2


def score(t, k):
    if not k:
        return 0
    r = 1+(k-1) % (2*t)
    return k-r+sigma(t, r)


def best(m, k, limit=None):
    if not k:
        return 0
    bound = max(2*k-2, k*k//4)
    # For the budget test, t>2k can help only via a pair with t<=k^2/4.
    # The two possible extra t at the endpoint are harmless to include.
    if limit is not None:
        bound = min(max(2*k, k*k//4), limit)
    choices = [t for t in divisors(m) if t <= bound and m//t % 2]
    return min([k] + [score(t, k) for t in choices])


def value(q, d, k, j, p=None):
    if p is None:
        p = q
    if not prime(p) or p == 2 or q <= 1:
        raise ValueError('Use an odd prime power and give the prime characteristic')
    z = q
    while z % p == 0:
        z //= p
    if z != 1:
        raise ValueError('q must be a power of p')
    if d % 2 or d < 0 or k < 0 or not L(d, k) <= j < L(d, k+1):
        raise ValueError('Require d even, k nonnegative and L_k <= j < L_(k+1)')
    if q < 136*(d+2)**2 - 30*(d+2) + 1:
        raise ValueError('Below the sufficient bound for the inverse theorem')
    short = (2*k+3)**2 < d
    if not short and (k+2)*(160*p+16*d) > d*p:
        raise ValueError('Neither block theorem applies')
    if (j-k) % 2:
        a = k+1
    else:
        A = (j-L(d, k)-2+k)//2
        limit = None if short else d-k-2-A
        switch = A >= k or (A >= 0 and best((q-1)//2, k, limit) <= A)
        a = k+2 if switch else k
    return (d+1)*q+1-2*j, q+1+d-2*a


def check():
    for q in [366199, 366193]:
        w, ans = value(q, 50, 2, 96)
        assert (w, ans) == (51*q-191, q+(43 if q % 4 == 3 else 47))
        print(q, 'lines', w, 'least size', ans)
    q, k, t = 1694415948377, 665, 110284
    m = (q-1)//2
    assert m == t*7682057 and prime(7682057)
    assert best(m, k) == 664
    print('Short divisor list', [(n, score(n, k)) for n in divisors(m)
                                   if n <= k*k//4 and m//n % 2])
    T = [(m//t)*x for x in witness(t, k)]
    sums = Counter((x+y) % (2*m) for x, y in combinations_with_replacement(T, 2))
    even = sum(x % 2 == 0 for x in sums)
    assert even == k-1 and len(sums)-even == t
    assert all(v >= (1 if x % 2 else 2) for x, v in sums.items())
    print('Order', 2*t, 'even sums', even, 'odd sums', len(sums)-even)
    for d in [111614, 111616]:
        j = L(d, k)+k
        w, ans = value(q, d, k, j)
        assert ans == q+(110285 if d == 111614 else 110283)
        print('q', q, 'd', d, 'j', j, 'lines', w, 'least size', ans)
    print('PASS arithmetic checks and finite capacity switch')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    if len(sys.argv) == 1:
        check()
    else:
        print(value(*map(int, sys.argv[1:])))
