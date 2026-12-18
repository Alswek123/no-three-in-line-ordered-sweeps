"""Exact arithmetic spot checks for Lattice.tex. No third-party dependencies.

The paper is self-contained. These finite tests do not prove the asymptotic
estimates or the selection lemma. Run with Python 3.10+ without -O.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd


def quadratic_integral(A, B):
    """Coefficients in z=1-x of K for f(x)=A+B(1-x)^2."""
    # Terms (coefficient, power of z, power of t) in f(x-t).
    terms = [(A, 0, 0), (B, 2, 0), (2 * B, 1, 1), (B, 0, 2)]
    coeff = [Q(0)] * 6
    for (p, i, j), (q, k, l) in product(terms, repeat=2):
        # f(x-tu) in the second factor contributes u^l.
        # Integrate u in [0,1], then t in [0,1-z].
        power = j + l + 1
        scale = p * q / (l + 1) / power
        for t in range(power + 1):
            coeff[i + k + t] += scale * comb(power, t) * (-1) ** t
    return coeff


def check_constants():
    # The tangent addition formula and elementary bounds in the paper
    # justify the lower bound on pi. Here only rational comparisons are made.
    tan2 = 2 * Q(1, 5) / (1 - Q(1, 5) ** 2)
    tan4 = 2 * tan2 / (1 - tan2**2)
    assert (tan4 - Q(1, 239)) / (1 + tan4 / 239) == 1
    pi0 = Q(157, 50)
    assert 16 * (Q(1, 5) - Q(1, 375)) - Q(4, 239) > pi0
    risk = Q(1001, 1000) ** 2 * (6 / pi0**2 + Q(3, 8))
    assert risk < Q(99, 100)
    print("Uniform risk coefficient is below", risk, "< 99/100")
    for A, B, den, expected, target in [
        (Q(3, 5), Q(6, 5), 125, [97, -15, 50, -85, 0, -47], Q(17, 50)),
        (Q(4, 7), Q(9, 7), 980, [748, -65, 420, -680, 0, -423], Q(7, 20)),
    ]:
        assert A > 0 and B > 0 and A + B / 3 == 1 and A + B < Q(19, 10)
        coeff = quadratic_integral(A, B)
        assert coeff == [Q(v, den) for v in expected]
        # K(z)=K(0)-z(a*z^2+b*z+c)-e*z^5.
        a, b, c = -coeff[3], -coeff[2], -coeff[1]
        assert a > 0 and b**2 < 4 * a * c and coeff[5] < 0
        M = coeff[0]
        assert 1 / (2 * M) - 3 / pi0**2 > target
        print("Integral numerators", expected, "over", den,
              "max", M, "threshold", 1 / (2 * M), "- 3/pi^2 >", target)
    assert (34 * 680, -34 * 420, 34 * 65) == (
        5 * 68**2, -10 * 68 * 21, 5 * 21**2 + 5
    )


def check_divisors():
    phi = [0] + [sum(gcd(i, d) == 1 for i in range(1, d+1))
                 for d in range(1, 101)]
    for a in range(1, 101):
        assert sum(gcd(a, b) for b in range(1, a + 1)) == sum(
            phi[d] * (a // d) for d in range(1, a + 1) if a % d == 0
        )
    for n in range(2, 26):
        for r in range(n):
            # Weighted inner sums of (13) before taking the integral limit.
            f = [4 * n**2 + 9 * (n - r + a)**2 for a in range(r + 1)]
            lhs = sum(Q(f[a] * f[b] * gcd(a, b), a)
                      for a in range(1, r + 1) for b in range(1, a + 1))
            rhs = sum(Q(phi[d] * f[d*k] * sum(f[d*l] for l in range(1, k+1)), d*k)
                      for d in range(1, n + 1) for k in range(1, r // d + 1))
            assert lhs == rhs
    print("Divisor sums through a=100 and weighted inner sums through n=25 passed")


def check_column_counts():
    checked = 0
    for n in range(2, 14):
        for y in range(n):
            rows = range(-y, n - y)
            for a in range(1, n):
                for b in range(1, a+1):
                    g = gcd(a, b)
                    h, l = a // g, b // g
                    values = Counter(b*z-a*w for z, w in product(rows, repeat=2))
                    assert all(t % g == 0 and h * v <= h + n
                               for t, v in values.items())
                    for T in range(8):
                        J = T // g
                        actual = sum(values[t] for t in range(-T, T+1) if t)
                        assert actual * h <= 2 * J * (h + n)
                        # Count z with w unrestricted, once by divisibility
                        # and once by complete periods plus one cyclic interval.
                        div = sum((l*z-j) % h == 0 for z in rows
                                  for j in range(-J, J+1) if j)
                        A = {(t-y) % h for t in range(n % h)}
                        inv = pow(l, -1, h) if h > 1 else 0
                        cyclic = 2 * J * (n // h) + sum(
                            (inv*j) % h in A for j in range(-J, J+1) if j
                        )
                        assert actual <= div == cyclic
                        checked += 1
                for T in range(8):
                    tied = n * sum(1 for w in rows if w < 0 and abs(a*w) <= T)
                    assert tied * a <= 2 * n * T
    print(checked, "positive-gap row counts and all tested column ties passed")


def check_local_updates():
    """Single-slot identities, including capacity-one and capacity-two parts."""
    for u in range(1, 50):
        p = Q(u, 100)
        assert p * 0 + (1 - p) * (1 / (1 - p)) == 1
        for r in range(1, 9):
            assert (1 - p) * (1 / (1 - p))**r == (1 - p)**(1-r)
    histories = 0
    for capacity in [1, 2]:
        for outcomes in product([0, 1], repeat=8):
            F, S, successes = Q(1), Q(0), 0
            for i, x in enumerate(outcomes):
                if successes == capacity:
                    assert F == 0
                    break
                p = Q((i + 1) * (1 + successes), 100)
                assert 1 <= F <= 1 / (1 - S)
                S += p / F
                if successes == capacity - 1:
                    old = F
                    F *= (1 - x) / (1 - p)
                    if not x:
                        assert 1 / F == 1 / old - p / old
                successes += x
                if successes < capacity:
                    assert 1 <= F <= 1 / (1 - S)
                else:
                    assert F == 0
            histories += 1
    print("Local multiplier identities and", histories, "binary histories passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active.")
    check_constants()
    check_divisors()
    check_column_counts()
    check_local_updates()
