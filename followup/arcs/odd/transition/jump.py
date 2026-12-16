"""Integer evaluations of the transition formulas. Standard Python, without floats."""
from functools import lru_cache
from math import isqrt
from sys import argv


def ceiling_sqrt(n):
    return isqrt(n-1)+1


@lru_cache(None)
def large_prime(q):
    return q >= 10**9 and q % 2 and all(q % a for a in range(3, isqrt(q)+1, 2))


def endpoints(n, v):
    u = n-v
    lo = u//2-n//2+u*v-v*(v-1)//2
    return lo, lo+v*(v-1)


def C(n):
    return n*(n-1)//2-n//2


def first_true(lo, hi, predicate):
    """Index of first true, or hi+1 if all false."""
    while lo <= hi:
        mid = (lo+hi)//2
        if predicate(mid):
            hi = mid-1
        else:
            lo = mid+1
    return lo


def gap(n, D):
    b = isqrt(n-4)
    i = first_true(0, b, lambda t: endpoints(n, t)[1] >= D)
    return i if i <= b and endpoints(n, i)[0] > D else 0


def H(n):
    return endpoints(n, isqrt(n-4))[0]-2


def T(q, n):
    return C(n+4)-2*q


def first(q, w):
    n = (w+q-1)//q
    return n+(q*w-n) % 4


def critical(q):
    """Evaluate the exact integer expression for J(q) in the paper."""
    if q < 10**9 or q % 2 != 1:
        raise ValueError('Expected an odd order at least 10^9')
    a = ceiling_sqrt(q)
    b = isqrt(9*q)//2
    n = 2*(first_true(a, b, lambda i: H(2*i) <= T(q, 2*i))-1)
    assert 2*a <= n <= 2*b and H(n) > T(q, n) and H(n+2) <= T(q, n+2)
    j = first_true(1, isqrt(n-4), lambda i: endpoints(n, i)[0]-2 > T(q, n))
    D = max(T(q, n), endpoints(n, j-1)[1])+2
    w = n*q-2*D
    assert gap(n, D) == j and D > T(q, n) and 0 < w and 4*w <= q*q
    assert first(q, w) == n
    return w, n, D, j


def upper_at_jump(q):
    w, n, D, _ = critical(q)
    j = (q+1)//2+D
    v = first_true(1, n//4, lambda i: endpoints(n, i)[0]+i > j)-1
    e, c = divmod(j-endpoints(n, v)[0]-v, 2)
    assert 1 <= v <= n//4 and 0 <= e and 3*v+e <= n <= (q-1)//2
    assert (n+1)*q+1-2*(endpoints(n, v)[0]+v+c+2*e) == w
    return q+1+n-2*(v+c)


def prime_value(q, w):
    """Return exact f or the proved lower bound in the jump case."""
    if not large_prime(q):
        raise ValueError('This explicit implementation requires a prime q >= 10^9')
    N = q*q+q+1
    if not 0 <= w <= N:
        raise ValueError('Input outside plane')
    if w % 2:
        w = N-w
    if w == 0:
        return '=', 0
    n = first(q, w)
    D = (n*q-w)//2
    if 40000 <= n and n*n <= 9*q:
        if D <= C(n) and not gap(n, D):
            return '=', n
        if D <= T(q, n):
            return '=', n+4
        return '>=', q-n-1
    if n*n <= 9*q or w > N-ceiling_sqrt(25*q**3):
        raise ValueError('Outside the ranges certified by this program')
    bound = n+4*ceiling_sqrt(q)
    while gap(n, D):
        n += 4
        D += 2*q
        assert n <= bound
    v = min(n-1, (q+1)//2, q+4-n)
    assert 40000 <= n <= q and D <= endpoints(n, v)[1]
    return '=', n


def linear_check(q):
    """Search by scanning successive even sizes and all possible gap endpoints."""
    answer = 0
    for n in range(2*ceiling_sqrt(q), isqrt(9*q)+1, 2):
        if (n+4)*(n+2)//2-2*q >= n*ceiling_sqrt(n):
            break
        v = 1
        last = 0
        while v*v <= n-4:
            r = n-v
            lo = r//2-n//2 + r*v-v*(v-1)//2
            min_D = max(last, (n+4)*(n+2)//2-2*q)+2
            if min_D < lo:
                answer = max(answer, n*q-2*min_D)
            last = lo+v*(v-1)
            v += 1
    return answer


def check():
    for n in range(4, 301):
        b = isqrt(n-4)
        missing = set()
        for i in range(1, b+1):
            s = endpoints(n, i-1)[1]
            e = endpoints(n, i)[0]
            assert e-s == 2*((n-i*i)//2)
            missing.update(range(s+2, e, 2))
        for D in range(0, C(n)+1, 2):
            assert (D in missing) == bool(gap(n, D))
    print('PASS all gap indicators, n=4..300')
    for q in (1000000007, 1000000009, 2147483647, 32416190071, 1099511627791):
        assert large_prime(q)
        w, n, D, i = critical(q)
        assert linear_check(q) == w
        assert prime_value(q, w) == ('>=', q-n-1)
        assert prime_value(q, w-2) == prime_value(q, w+2) == ('=', n+2)
        assert (upper_at_jump(q)-n) % 4 == 0
        print('q', q, 'n*', n, 'gap', i, 'D', D)
        print('J', w, 'f(J) >=', q-n-1, 'upper', upper_at_jump(q), 'f(J +/- 2) =', n+2)
        N = q*q+q+1
        for j in range(1, 64):
            w1 = 2*((j*N)//128)
            ans = prime_value(q, w1)
            assert ans[0] == '=' and ans == prime_value(q, N-w1)
            assert (q*ans[1]-w1) % 4 == 0
    print('PASS five last inputs by two searches, adjacent tests and 315 interior pairs')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    if len(argv) == 1:
        check()
    elif len(argv) == 2:
        q = int(argv[1])
        if not large_prime(q):
            raise ValueError('Use a prime at least 10^9')
        print('J(q), n*, D, gap', critical(q))
    else:
        print('f(w)', *prime_value(*map(int, argv[1:])))
