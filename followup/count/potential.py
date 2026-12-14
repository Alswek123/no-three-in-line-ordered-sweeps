"""Exact projection test for upper.md. Python 3.10+ and the standard library."""
from fractions import Fraction as Q
from math import factorial
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ceiling import power, projection, convex_integral, up


def check():
    raw = Path(__file__).with_suffix(".dat").read_bytes().replace(b"\r\n", b"\n")
    if sha256(raw).hexdigest() != "c656a7b42bebc35c9118d627ec81e3bf117b80fbaed0f447389f27df311cb4a5":
        raise ValueError("unexpected potential table")
    data = list(map(int, raw.split()))
    r, J, den = data[:3]
    if (r, J, den) != (11, 64, 10**18) or len(data) != 3+J*(r+1):
        raise ValueError("dimensions")
    rows = [power(data[i:i+r+1]) for i in range(3, len(data), r+1)]
    marginal, mixed = projection(rows, den)
    p = -up(mixed - 2*marginal[0] + 2*sum(abs(x) for x in marginal[1:]))
    g = up(sum(convex_integral(row, den, 7, True) for row in rows)/(2*J))
    if p <= 0 or g <= 0:
        raise ValueError("nonpositive test")
    certified = 24*p**3 / ((Q(355, 113)*g)**2)
    print("P lower", p, "G upper", g)
    print("K/d lower (rounded down)", int(certified*10**8), "/ 100000000")
    k = Q(39, 25)
    if certified <= k:
        raise ValueError("insufficient pressure")

    # U_k(c)<b is equivalent to sinh(sqrt(k)*b)/sqrt(k)>c.
    for d, m, b in [(1, 1000, 839), (1, 1532, 1125), (1, 2000, 1319),
                    (2, 1000, 756), (2, 1147, 824), (2, 1577, 990)]:
        x = Q(b, 1000)
        truncated = sum((d*k)**i * x**(2*i+1) / factorial(2*i+1) for i in range(9))
        if truncated <= Q(m, 1000):
            raise ValueError((d, m, b))
        print("d =", d, "m/n =", m, "/ 1000    U <", b, "/ 1000")

    if sum(Q(12*113**2, 355**2)**i * Q(139, 100)**(2*i+1) /
           factorial(2*i+1) for i in range(9)) <= 2:
        raise ValueError("constant test")
    print("PASS")


if __name__ == "__main__":
    check()
