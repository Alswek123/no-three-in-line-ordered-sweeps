"""Divisor recurrence and explicit witnesses in C_(2m). No subset search."""
from functools import lru_cache
from math import gcd, isqrt, lcm


@lru_cache(None)
def divisors(m):
    small = [i for i in range(1, isqrt(m)+1) if m % i == 0]
    return tuple(small + [m//i for i in reversed(small) if i*i != m])


@lru_cache(None)
def cost(m, k):
    if m < 1 or not 0 <= k <= 2*m:
        raise ValueError('Require m >= 1 and 0 <= k <= 2m')
    if k >= m or k <= (m & -m):
        return min(k, m), 'interval', 0, 0
    best = k, 'interval', 0, 0
    for t in divisors(m)[:-1]:
        if m//t % 2:
            r = (k-1) % (2*t)+1
            best = min(best, (k-r+cost(t, r)[0], 'odd', t, r))
    if m % 2 == 0 and k > m//2:
        h = m//2
        best = min(best, (h+cost(h, k-h)[0], 'half', h, k-h))
    for c in divisors(m)[:-1]:
        for d in divisors(m)[:-1]:
            if c <= d and k <= c+d and lcm(c, d) == m:
                best = min(best, (c+d-gcd(c, d), 'pair', c, d))
    return best


def sigma(m, k):
    return cost(m, k)[0]


def witness(m, k):
    value, how, t, r = cost(m, k)
    if how == 'interval':
        return list(range(k))
    if how == 'odd':
        n = m//t
        b = (k-r)//(2*t)
        full = [i+n*j for i in range(b) for j in range(2*t)]
        return full + [b+n*j for j in witness(t, r)]
    if how == 'half':
        return list(range(0, 2*m, 4)) + [2*j+1 for j in witness(t, r)]
    if how == 'pair':
        P = [2*i*(m//t) for i in range(t)]
        Q = [2*i*(m//r)+1 for i in range(r)]
        return (P+Q)[:k]
    raise ValueError((m, k, value, how))


def count(m, T):
    """Direct rotations of bit sets of residues of C_m."""
    mask = (1 << m)-1
    out = 0
    for parity in (0, 1):
        part = [a//2 for a in T if a % 2 == parity]
        s = sum(1 << i for i in part)
        for i in part:
            q = i+parity
            out |= ((s << q) | (s >> (m-q))) & mask
    return out.bit_count()


def check(limit=300):
    checked = 0
    branches = set()
    for m in range(1, limit+1):
        for k in range(2*m+1):
            T = witness(m, k)
            assert len(T) == len(set(T)) == k
            assert all(0 <= a < 2*m for a in T)
            value, how, _, _ = cost(m, k)
            branches.add(how)
            assert count(m, T) == value, (m, k, T, value)
            if k <= m and k:
                bound = max(2*k-2, k*k//4)
                def reduced(t):
                    r = 1+(k-1) % (2*t)
                    return k-r+sigma(t, r)
                assert value == min([k] + [reduced(t) for t in divisors(m)
                                           if m//t % 2 and t <= bound])
            checked += 1
    print(checked, 'witnesses verified for m=1..'+str(limit))
    print('construction types', sorted(branches))
    print('m=20, k=9', cost(20, 9), witness(20, 9))
    print('m=10, k=9', cost(10, 9), witness(10, 9))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    check()
