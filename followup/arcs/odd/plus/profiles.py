"""Small integer table for the argument at q=17,19. Standard Python 3."""
from itertools import product


def vectors(limits):
    return product(*(range(x+1) for x in limits))


def profiles(n, d):
    weights = [1, 2, 4, 6]
    limits = [(n-5)//w if 2*s-4 <= d else 0
              for s, w in enumerate(weights, start=3)]
    for t, b, c, f in vectors(limits):
        w = t + 2*b + 4*c + 6*f
        j_total = 3*t + 8*b + 15*c + 24*f
        if w > n-5 or 3*t+4*b+5*c+6*f < n:
            continue
        if d*(n+2-d) <= 2*j_total <= 2*n*(d//2):
            yield (t, b, c, f)


def allowed(n, d, j, total, on):
    minima = [3, 4 + (j >= 3) + (j >= 5), 6 + (j >= 5), 8 + (j >= 7)]
    rest = n - sum(s*cnt for s, cnt in enumerate(on, start=3))
    if rest < 0:
        return False
    g_cost, u_cost = rest, 0
    for s, (a, b, low) in enumerate(zip(total, on, minima), start=3):
        mult = max(j, low)
        g_cost += b*min(s, mult-2*s+4)
        u_cost += b*(mult-j)
        if a > b:
            if d-j < min(s, 2*s-4):
                return False
            if s >= 5 and d-j == s:
                return False
            if s == 4 and d-j <= 5 and a-b >= 2:
                return False
    return g_cost <= d-2 and u_cost <= d-j


for n in (20, 22):
    for d in range(6, 10):
        pool = list(profiles(n, d))
        remain = [(a, j, x) for a in pool for j in range(2, d+1)
                  for x in vectors(a) if allowed(n, d, j, a, x)]
        print(f'n={n} d={d} profiles={len(pool)} retained={len(remain)}')
        for a, j, x in remain:
            print(f'  total={a} j={j} on_line={x}')
