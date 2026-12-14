"""Exact checks for the two jumps, the short chain and the first long gap.

The independent Lean proof has no dependency on this program.
"""
from fractions import Fraction as Q

from periodic_count import count
from periodic import alpha, gamma, delta, vL, T, a, j, K, require


def q(s):
    return Q(str(s))


def rat(s):
    z = q(s)
    return K(z.numerator)/z.denominator


def verify_box(x, y, z):
    L = q('.148083')*y-q('1.96314')*x
    U = q('.148084')*z-q('1.96313')*x
    c = q('.79642')*x+q('.000027')
    large = lambda t: q('.077445')*t-(t*t+q('.031753')**2)/2
    small = lambda t: q('.077445')*t-t*t
    m = q('.03')
    require(0 <= L <= U <= q('.148083'), "phase")
    low = min(small(L), large(m)) if L <= m else large(L)
    margin = min(low, large(U))-c
    require(margin > 0, "cost")
    print("PASS box with X =", x, "residual margin times 10^9 floored", int(margin*10**9))


def jumps():
    require(rat('.148083') < delta < rat('.148084') and
            rat('1.96313') < vL < rat('1.96314') and j > rat('.077445') and
            a < rat('.031753') and T < rat('.79642'), "parameters")
    require(Q(4, 3*50000) < q('.000027'), "tail")
    shift = rat('.0000001')
    require(0 < 1837-1165*alpha < rat('.000743')-shift, "predecessor left")
    require(0 < 768*alpha-1211 < rat('.000369')-shift, "predecessor right")
    require(0 < 1139*alpha-1796 < rat('.0025921')-rat('.000743'), "jump up")
    require(0 < 626-397*alpha < rat('.001481')-rat('.000369'), "jump down")
    require(rat('.614')-rat('.94') < 1139*gamma-1507 < rat('.7461')-rat('1.072'),
            "second phase up")
    require(rat('.81665')-rat('.97') < 525-397*gamma < rat('.88275')-rat('1.036'),
            "second phase down")
    for row in [('.000743', '.072', '.94'), ('.0025921', '.614', '.7461'),
                ('.000369', '.036', '.97'), ('.001481', '.81665', '.88275')]:
        verify_box(*map(q, row))


def finite():
    sides = [n for n, _ in count(53000)]
    require(sides[0] <= 1933 and sides[-1] >= 50000, "endpoints")
    distances = [(b-a, a, b) for a, b in zip(sides, sides[1:])]
    require(max(v[0] for v in distances) == 1933, "long gap")
    long_gap = next(t for t in distances if t[0] == 1933)
    print("PASS first gap of length 1933 in the sufficient test", long_gap[1:])
    start = 0
    chain = []
    while start < 50000:
        start = max(n for n in sides if start < n <= start+1933)
        chain.append(start)
    print("PASS short chain", len(chain), chain)


if __name__ == "__main__":
    jumps()
    finite()
