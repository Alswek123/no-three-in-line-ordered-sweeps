"""Reproduce f(r) for all 134 possible r at order 11.

Run with paths to the two compiled search programs. No stored search output
or previously asserted lower bounds enter this check.
"""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import re
from subprocess import run
from sys import argv

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
if len(argv) != 3:
    raise SystemExit('python -B -S verify.py ./few_odd ./few_even')

folder = Path(__file__).resolve().parent
q = 11
N = 133
F = range(q)
pg = [(x, y, 1) for x in F for y in F] + [(1, y, 0) for y in F] + [(0, 1, 0)]
row = [sum(1 << i for i, (a, b, c) in enumerate(pg) if (x*a+y*b+z*c) % q == 0)
       for x, y, z in pg]
assert len(pg) == len(set(row)) == N
assert all(x.bit_count() == 12 for x in row)
assert all((x & y).bit_count() == 1 for x, y in combinations(row, 2))


def apply(indices):
    bits = 0
    for i in indices:
        bits ^= row[i]
    return {x for x in range(N) if bits >> x & 1}


# Verify the witnesses and all their complements by direct incidence.
values = {}
all_indices = set(range(N))
for index, line in enumerate((folder/'witnesses.txt').read_text('ascii').splitlines()):
    r, k, *ids = map(int, line.split())
    S = set(ids)
    assert r == index and len(ids) == len(S) == r and S <= all_indices
    T = apply(S)
    assert len(T) == k and k % 2 == 0 and T == apply(all_indices-S)
    assert apply(T) == (S if r % 2 == 0 else all_indices-S)
    values[r] = values[N-r] = k
assert index == 66 and sorted(values) == list(range(134))
print('PASS 67 explicit sets and their 67 complements', flush=True)


def exhaust(binary, k, odd):
    result = run([str(Path(binary).resolve(strict=True)), str(k)], check=True,
                 capture_output=True, encoding='ascii')
    assert not result.stderr
    last = result.stdout.strip().splitlines()[-1]
    if odd:
        cap = {12: 3, 13: 4, 14: 9, 16: 17}[k]
        assert last.startswith(f'DONE few odd lines n={k} budget={cap} reached')
    else:
        cap = {10: 43, 12: 33, 14: 31, 18: 19}[k]
        lo, hi = (4 if k == 18 else 3), min(12, k-2)
        assert last.startswith(f'DONE n={k} cap={cap} h={lo}..{hi} j=2..11 reached')
    hits = set(map(int, re.findall(r'^REACHED (\d+)$', result.stdout, re.M)))
    assert hits == {int(x.split(':')[0]) for x in last.split('reached')[1].split()}
    print(last, flush=True)
    return cap, hits


low = {k: exhaust(argv[1], k, True) for k in (12, 13, 14, 16)}
high = {k: exhaust(argv[2], k, False) for k in (10, 12, 14, 18)}


def possible_line(k, odd, h):
    """Necessary conditions with h points on a largest line."""
    if h < 2 or h > min(12, k):
        return False
    K = (12*k-odd)//2
    m = k-h
    if m <= 1:
        return K == h//2 + h*m
    if K*(h if h % 2 else h-1) < comb(k, 2):
        return False
    if K < h//2 + h*m - comb(m, 2) or K < h//2 + h*((m+1)//2):
        return False
    # With maximum three and equality, all nonsingleton secants are
    # triples. From any selected point the other points come in pairs.
    if h == 3 and 3*K == comb(k, 2) and k % 2 == 0:
        return False
    return True


def impossible(r, k):
    # k is a proposed smaller even result for input size r.
    if r <= 12:
        assert k < r*(13-r)
        return 'arc bound'
    if r in (13, 14):
        gap = k-r*(13-r)
        if gap % 4:
            return 'residue'
        cap, hits = low[r]
        assert gap <= 4*cap and k not in hits
        return f'odd on {r}'
    # The polarity sends a result of size k to r or N-r odd lines.
    odd = r if r % 2 == 0 else N-r
    gap = odd-k*(13-k)
    if gap % 4 or gap < 0 or odd > 12*k:
        return 'residue or incidence'
    H = [h for h in range(2, 13) if possible_line(k, odd, h)]
    if not H:
        return 'line bounds'
    if k in low and gap <= 4*low[k][0]:
        assert odd not in low[k][1]
        return f'odd on {k}'
    if k in high and N-odd <= high[k][0]:
        assert min(H) >= (4 if k == 18 else 3)
        assert max(H) <= min(12, k-2)
        assert N-odd not in high[k][1]
        return f'even on {k}'
    raise AssertionError(('not covered', r, k, odd, H))


reasons = Counter()
for r in range(67):
    for k in range(0, values[r], 2):
        reasons[impossible(r, k)] += 1
assert sum(reasons.values()) == sum(values[r]//2 for r in range(67))
print('PASS all', sum(reasons.values()), 'smaller even candidates for the first half')
for name, freq in sorted(reasons.items()):
    print(f'  {name} -> {freq}')
print('Previously interval-valued entries in Table 5')
for r in (14, 15, 18, 19, 20, 31):
    print(f'  f({r}) = {values[r]}')
print('r from 0 through 66')
print(' '.join(str(values[r]) for r in range(67)))
print('PASS all sizes at order 11')
