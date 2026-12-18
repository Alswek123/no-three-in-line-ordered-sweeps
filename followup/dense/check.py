"""Independent finite enumeration for Dense.pdf, Part I. No dependencies.

Run python -B -S dense_lift.py with assertions enabled.
The finite examples only need 4 <= q <= P/4. The asymptotic proof
specifies which q to take on large boards.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt


def check(P, q):
    assert 4 <= q <= P // 4
    assert all(P % j for j in range(2, isqrt(P) + 1))
    centres = [x for x in range(P) if q < (q*x) % P <= (P-1)//2]
    labels = [(x, t) for x in centres for t in range(1, q+1)]
    sites = [(P*x + q*t, P*((x*x) % P) + t*t) for x, t in labels]
    k = len(sites)
    N = P*P + q*q
    assert len(set(sites)) == k == q*len(centres) == q*((P-1)//2-q)
    assert all(0 <= c < N for point in sites for c in point)

    # Enumerate actual integer-grid pairs, without using their labels.
    # In any collinear triple its earliest site sees two equal directions.
    heights = Counter()
    slope_sums = Counter()
    for i, (x, y) in enumerate(sites):
        directions = set()
        for X, Y in sites[i+1:]:
            a, b = X-x, Y-y
            g = gcd(a, b)
            a, b = a//g, b//g
            if a < 0 or (a == 0 and b < 0):
                a, b = -a, -b
            assert (a, b) not in directions, (P, q, i, a, b)
            directions.add((a, b))
            heights[max(a, abs(b))] += 1
            if a and (q*b) % a == 0:
                s = (q*b)//a
                if 2 <= s <= 2*q:
                    slope_sums[s] += 1
    assert sum(heights.values()) == k*(k-1)//2

    expected = Counter(t+u for t in range(1, q) for u in range(t+1, q+1))
    for s in expected:
        expected[s] *= len(centres)
    assert slope_sums == expected
    internal = Counter()
    for s, count in slope_sums.items():
        internal[max(s, q)//gcd(s, q)] += count
    assert all(heights[h] >= v for h, v in internal.items())
    R = Fraction(sum(gcd(q, s) for s in range(1, q+1)), q)
    E_internal = sum(Fraction(v, h) for h, v in internal.items())
    assert E_internal >= Fraction(k, 4) * (R - 1)
    # Check the two bounds in (A) point by point.
    for t in range(1, q+1):
        den = [q//gcd(q, t+u) for u in range(1, q+1)]
        test = [max(q, t+u)//gcd(q, t+u) for u in range(1, q+1) if u != t]
        for H in range(1, 2*q+1):
            J = sum(h <= H for h in test)
            assert sum(2*d <= H for d in den) - 1 <= J <= sum(d <= H for d in den)
    if q >= 16:
        for h in range(1, q+1):
            if q % h == 0:
                phi = sum(gcd(a, h) == 1 for a in range(1, h+1))
                assert 16 * internal[h] >= k * phi
    print(f"P={P} q={q} k={k} pairs={k*(k-1)//2} "
          f"R={R} internal_energy={E_internal} OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for params in ((17, 4), (23, 5), (41, 6), (53, 12), (127, 30), (173, 42)):
        check(*params)
