"""Projection selectors and explicit finite checks of the paired constructions."""
from dataclasses import dataclass
from itertools import combinations, islice
from math import isqrt


def generator(p):
    assert p >= 3 and all(p % i for i in range(2, isqrt(p)+1))
    d = {i for i in range(2, isqrt(p-1)+1) if (p-1) % i == 0}
    d.update((p-1)//i for i in d.copy())
    return next(g for g in range(2, p) if all(pow(g, i, p) != 1 for i in d))


def powers(h, g, start, count):
    x = pow(g, start, h)
    for _ in range(count):
        yield x
        x = x*g % h


def projection_counts(h, g, start, v, sign):
    """Run of length v. Accumulate all unordered pairs by index sum."""
    assert 2*v-3 < h-1
    result = {}
    for i, x in enumerate(powers(h, g, 2*start+1, 2*v-3), 1):
        width = min(i, 2*v-2-i)
        result[sign*x % h] = (width+1)//2
    assert sum(result.values()) == v*(v-1)//2
    return result


def upper(a, v):
    return (a-v)//2-a//2+v*(a-v)+v*(v-1)//2


def select(h, g, start, a, D, sign):
    assert D % 2 == 0 and 0 <= D <= upper(a, a-1)
    v = next(i for i in range(a) if upper(a, i) >= D)
    need = (upper(a, v)-D)//2
    sizes = projection_counts(h, g, start, v, sign)
    selected = set()
    for w, t in sorted(sizes.items(), key=lambda item: -item[1]):
        if need >= t:
            selected.add(w)
            need -= t
    assert not need and len(selected) <= a-v
    return list(powers(h, g, start, v)), set(sizes), selected


def take(items, n):
    assert n >= 0
    chosen = set(islice(items, n))
    assert len(chosen) == n
    return chosen


@dataclass
class Frame:
    h: int
    X: set
    T: list
    Y: set
    S: list

    def observed_pair(self):
        """Use actual products of each pair, independently of the index formula."""
        p, X, T, Y, S = self.h, self.X, self.T, self.Y, self.S
        assert len(T) == len(set(T)) and len(S) == len(set(S))
        assert all(t and -t*t % p not in Y for t in T)
        assert all(s and s*s % p not in X for s in S)
        assert all((s*s-s*t+t*t) % p for t in T for s in S)
        overlap = len(X & Y)
        x_chords = sum(i*j % p in X for i, j in combinations(T, 2))
        y_chords = sum(-i*j % p in Y for i, j in combinations(S, 2))
        a, b = len(X)+len(T), len(Y)+len(S)
        P = len(X)//2 + len(T)*len(X) + len(T)*(len(T)-1)//2 - 2*x_chords
        Q = len(Y)//2 + len(S)*len(Y) + len(S)*(len(S)-1)//2 - 2*y_chords
        return a*(p+1)-2*P+b-2*overlap, b*(p+1)-2*Q+a-2*overlap

    def direct(self):
        """Count lines and points of the actual set, including infinity, for small p."""
        p = self.h
        affine = [[int(x in self.X) for _ in range(p)] for x in range(p)]
        infinity = [0]*p+[len(self.X) % 2]
        for t in self.T:
            slope = pow(t, -1, p)
            infinity[slope] ^= 1
            for x in range(p):
                affine[x][(slope*x+t) % p] ^= 1
        for y in self.Y:
            affine[y][0] ^= 1
        for s in self.S:
            affine[s*s % p][s] ^= 1
        on_inf = sum(infinity)
        n = sum(map(sum, affine))+on_inf
        W = (on_inf % 2)+sum((sum(row)+infinity[p]) % 2 for row in affine)
        for slope in range(p):
            for c in range(p):
                W += (infinity[slope]+sum(affine[x][(slope*x+c) % p] for x in range(p))) % 2
        if (len(self.X)+len(self.T)) % 2:
            W = p*p+p+1-W
        return n, W


def arrange(h, a, b, Xspec, Yspec, overlap, rays=frozenset(), chords=frozenset()):
    T, P, PX = Xspec
    S, Q, PY = Yspec
    x_forbid = (P-PX) | {s*s % h for s in S}
    y_forbid = (Q-PY) | {-t*t % h for t in T}
    assert not ((P | x_forbid) & (Q | y_forbid))
    assert not ((rays | chords) & (P | Q | x_forbid | y_forbid))
    assert not rays & chords
    X = set(PX | rays | chords)
    extra = a-len(T)-len(X)
    X |= take(iter(sorted(y_forbid-X)), min(extra, len(y_forbid-X)))
    X |= take((i for i in range(h) if i not in X and i not in x_forbid and i not in PY),
              a-len(T)-len(X))
    Y = set(PY)
    Y |= take(iter(sorted(rays)), len(rays)*b//h)
    Y |= take((i for i in range(h) if i in X and i not in rays and i not in y_forbid),
              overlap-len(X & Y))
    Y |= take((i for i in range(h) if i not in X and i not in Y and i not in y_forbid),
              b-len(S)-len(Y))
    assert len(X & Y) == overlap and len(X)+len(T) == a and len(Y)+len(S) == b
    assert not X & x_forbid and not Y & y_forbid
    return Frame(h, X, T, Y, S)


def prescribed(h, n, W):
    """Implement the two-residue choice in Theorem 1 over a prime field."""
    g = generator(h)
    N = h*h+h+1
    assert (W-h*n-n % 2) % 4 == 0
    r, s = min(n, N-n), min(W, N-W)
    assert 2*h*(isqrt(h)+1)+2*h*(isqrt(isqrt(h))+1)+101*h < min(r, s)
    overlap = 0 if 10*(r+s) <= 9*h*h else h//4
    A = s % 2
    B = (r+2*overlap-A*h-A) % 4

    def number(x, y, mod):
        z = (x+h-1)//h-2
        z += (mod-z) % 4
        while True:
            # Test (zh+delta-x+y/h-2*overlap)^2 against the squared radical sum.
            lhs = (z*h+z % 2-x-2*overlap)*h+y
            tail = lhs*lhs-(4*z**3+100*h)*h*h
            if lhs >= 0 and tail >= 0 and tail*tail >= 1600*z**3*h**5:
                return z
            z += 4
    a, b = number(r, s, A), number(s, r, B)
    DX = (a*h+a % 2-r+b-2*overlap)//2
    DY = (b*h+b % 2-s+a-2*overlap)//2
    Xspec = select(h, g, (h-1)//5, a, DX, 1)
    Yspec = select(h, g, (h-1)//6, b, DY, -1)
    frame = arrange(h, a, b, Xspec, Yspec, overlap)
    assert frame.observed_pair() == (r, s)
    return frame, n > N//2
