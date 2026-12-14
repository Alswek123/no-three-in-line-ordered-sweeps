"""Small exact checks for the random-prefix argument in upper.md. Standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd


def line(a, b):
    (x, y), (u, v) = sorted((a, b))
    k = gcd(u-x, v-y)
    s, t = (u-x)//k, (v-y)//k
    return s, t, x*t-y*s


def safe(s):
    return len({line(a, b) for a, b in combinations(s, 2)}) == comb(len(s), 2)


def ensure(test):
    if not test:
        raise ValueError("prefix check failed")


def audit(n, m, colour=None, anchor=False):
    board = [(x, y) for x in range(n) for y in range(n)
             if colour is None or (x+y) % 2 == colour]
    sets = [s for s in combinations(board, m)
            if (not anchor or board[0] in s) and safe(s)]
    ensure(sets)
    # Each prefix P has multiplicity equal to the number of sets that extend P.
    ways = [Counter(p for s in sets for p in combinations(s, j)) for j in range(m+1)]
    dist = []
    for j in range(m):
        level = {}
        for p, count in ways[j].items():
            den = count*(m-j)
            mass = {x: F(ways[j+1][tuple(sorted((*p, x)))], den)
                    for x in board if x not in p}
            level[p] = {x: v for x, v in mass.items() if v}
            ensure(sum(mass.values()) == 1)
        dist.append(level)

    eta = F(1, 3)
    earlier = F(0)
    checks = pairs = 0
    for j in range(m-1):
        actual = next_risk = F(0)
        for p, prob in dist[j].items():
            wt = F(ways[j][p], len(sets) * comb(m, j))
            by_r = {r: dist[j+1][tuple(sorted((*p, r)))] for r in prob}
            risk = bad = divergence = F(0)
            # Check distinct prefix blockers and the pair-law identities.
            for x, px in prob.items():
                ensure(sum(pr*by_r[r].get(x, 0) for r, pr in prob.items()) == px)
                for r, pr in prob.items():
                    ratio = by_r[r].get(x, 0)/px
                    ensure(ratio == by_r[x].get(r, 0)/pr)
                    if ratio < 1:
                        divergence += pr*px*(1 if not ratio else (1-ratio)**2/2)
                    if r == x:
                        continue
                    blockers = [a for a in p if line(a, x) == line(a, r)]
                    ensure(len(blockers) <= 1)
                    if blockers:
                        ensure(not ratio)
                        risk += pr*px
                    if ratio < 1-eta:
                        bad += pr*px
            ensure(risk <= divergence and eta**2*bad <= 2*divergence)
            actual += wt*risk
            if j == m-2:
                continue
            # Calculate the contribution of r two ways. Arbitrary probability
            # cutoffs here exercise the finite inequalities even at small n.
            full = F(0)
            lines = defaultdict(set)
            for x, y in combinations(prob, 2):
                lines[line(x, y)].update((x, y))
            for sites in lines.values():
                if len(sites) < 3:
                    continue
                full += sum(prob[r]*by_r[r].get(x, 0)*by_r[r].get(y, 0)
                            for r in sites for x in sites for y in sites
                            if x != y and x != r and y != r)
                for cutoff in (F(1, len(prob)), max(prob.values())):
                    light = [x for x in sites if prob[x] <= cutoff]
                    M = sum((prob[x] for x in light), F(0))
                    if not M:
                        continue
                    u = M
                    gain = loss = observed = F(0)
                    for r in light:
                        good = [x for x in light if x != r and
                                by_r[r].get(x, 0) >= (1-eta)*prob[x]]
                        mass = sum((prob[x] for x in good), F(0))
                        loss += prob[r]*(M-mass-prob[r])
                        gain += prob[r]*mass*(mass-cutoff)
                        observed += prob[r]*sum(by_r[r][x]*by_r[r][y]
                                                for x in good for y in good if x != y)
                    ensure(observed >= (1-eta)**2 * gain)
                    ensure(gain >= 3*u*u*M-2*u**3 -
                           (3*cutoff*u+cutoff**2/4)*M - 2*u*loss)
                    checks += 1
            next_risk += wt*full
            pairs += 1
        ensure(actual == j*earlier)
        earlier = next_risk
    print("n,m,colour,anchored", (n, m, colour, anchor),
          "sets", len(sets), "parents", pairs, "line tests", checks)


if __name__ == "__main__":
    audit(4, 5)
    audit(4, 5, anchor=True)
    audit(5, 5, 0)
    audit(5, 5, 1)
    print("PASS")
