"""An independent finite check that multiplicities matter in the budget test.
For C_40 and nine points, determine the minimum slot count for cost < 9.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement


def compress(U, parity):
    P = [2*x+parity for x in U]
    S = Counter((x+y) % 40 for x, y in combinations_with_replacement(P, 2))
    return P, S


def minimum():
    low = 40
    configurations = 0
    # Translation preserves costs. Put zero in the larger parity class.
    for a in range(5, 10):
        V = [compress(V, 1) for V in combinations(range(20), 9-a)]
        for core in combinations(range(1, 20), a-1):
            A, X = compress((0, *core), 0)
            if len(X) >= 9:
                continue
            for B, Y in V:
                if len(X.keys() | Y.keys()) > 8:
                    continue
                configurations += 1
                P = X+Y+Counter((x+y) % 40 for x in A for y in B)
                # With no projection selected every unordered pair costs one.
                cost = 45
                assert sum(P.values()) == cost
                gains = sorted((r-int(z % 2 == 0) for z, r in P.items()), reverse=True)
                for size, saving in enumerate(gains, 1):
                    cost -= saving
                    if cost < 9:
                        low = min(low, size)
                        break
    print('Translated candidates with fewer than nine even sums', configurations)
    print('Minimum slots for cost < 9 in C_40', low)
    assert configurations and low == 28


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    minimum()
