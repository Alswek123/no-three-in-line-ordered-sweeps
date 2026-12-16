"""Explicit square-order shortcuts. Use the sibling joint/families.py."""
from math import isqrt
from pathlib import Path
import sys

from peaks import by_distance
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'joint'))
from families import arrange, generator, select  # noqa: E402


def example(h, numerator, denominator, phase, drift):
    q = h*h
    g = generator(h)
    # w ≡ 0 modulo 4, w/q^2 = 2a/b + 2*drift/(100*h) + O(1/q).
    block = (numerator*q*100 + denominator*h*drift)//(200*denominator)
    w = 4*(q*block + (phase*q)//280)
    trials = []
    for t in range(denominator):
        v = (h+1)//2+t
        n = 4*((w+4*(q-2*v)-1)//(4*(q-2*v))-1)
        D = (n*q-w)//2
        W0 = 2*(n*v-D)-n-t*h-t*t-2*t
        trials.append((abs(2*W0-q), t, n, W0))
    _, t, n, W0 = min(trials)
    assert n % 4 == w % 4 and q//30 < W0 < q-q//30
    m = n-t
    a = m//h+4*isqrt(h)
    a += a % 2
    b = W0//h+4*isqrt(h)
    b += (m-b) % 2
    k = a*b//h
    if (a*h+b-2*k-m) % 4:
        k += 1
    D1 = (a*h+b-2*k-m)//2
    assert D1 % 2 == 0
    X = select(h, g, (h-1)//5, a, D1, 1)
    r = len(X[0])+len(X[0]) % 2
    # All t outside points lie on the same extended vertical.
    loss = t*r+t*(t-1)//2-((r+t)//2-r//2)
    W = W0-2*loss
    D2 = (b*h+b % 2+a-2*k-W)//2
    assert D2 % 2 == 0
    Y = select(h, g, (h-1)//6, b, D2, -1)
    frame = arrange(h, a, b, X, Y, k)
    # A simultaneous permutation of two free labels keeps the matching.
    reserved = X[1] | Y[1] | {s*s % h for s in frame.S} | {-s*s % h for s in frame.T}
    assert 0 not in reserved
    spare = next(i for i in range(1, h)
                 if i not in frame.X and i not in frame.Y and i not in reserved)
    for seats in (frame.X, frame.Y):
        if 0 in seats:
            seats.remove(0)
            seats.add(spare)
    assert frame.observed_pair() == (m, W)
    measured = len(set(frame.T)) + (len(frame.X) % 2)
    assert r == measured and 0 not in frame.X and 0 not in frame.Y
    assert t <= q-h
    # Directly sum half-multiplicities. Each off-vertical A point pairs
    # with every outsider, on separate lines. The vertical is counted once.
    M = ((h+1)*m-W)//2 + (m-measured)*t + (measured+t)//2-measured//2
    assert (q+1)*n-2*M == w
    other = by_distance(q, w)
    assert n < other <= q
    print('h', h, 'slope', str(numerator)+'/'+str(denominator), 'w', w)
    print('t', t, 'm', m, 'r', r, 'W_H', W, 'n', n,
          'first ordinary', other, 'saved', other-n, 'E/h', round((n*q-w)/(q*h), 7))
    return t


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    used = set()
    for h in (65537, 100003, 131071):
        for a, b, ph, drift in ((1, 3, 16, 0), (3, 7, 23, -20)):
            used.add(example(h, a, b, ph, drift))
    print('PASS 6 explicit upper bounds, distinct outsider counts', sorted(used))
