"""Independent integer tests for the displayed sets. No solver."""
from collections import Counter
from itertools import combinations
from math import comb, gcd
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent


def line(p, q):
    x, y = p
    u, v = q
    a, b, c = y-v, u-x, x*v-u*y
    d = gcd(a, b, c)
    if a < 0 or a == 0 and b < 0:
        d = -d
    return a//d, b//d, c//d


def area(p, q, r):
    x, y = p
    u, v = q
    a, b = r
    return abs((u-x)*(b-y)-(v-y)*(a-x))


def verify(points, n=23, e=1, k=35):
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert len(set(points)) == len(points) == k
    for x, y in points:
        assert type(x) is int and type(y) is int
        assert 0 <= x < n and 0 <= y < n and (x+y)%2 == e
    lines = Counter(line(p, q) for p, q in combinations(points, 2))
    assert len(lines) == comb(k, 2) and max(lines.values()) == 1
    values = [area(*t) for t in combinations(points, 3)]
    assert len(values) == comb(k, 3) and min(values) >= 2
    print(f"PASS n={n} e={e} k={k} unique lines={len(lines)} triples={len(values)}")
    print("Absolute determinant range", min(values), max(values))


def config_points(name, n, e, k):
    cfg = json.loads((HERE/name).read_text(encoding="utf8"))
    assert (cfg["side"], cfg["colour"], cfg["size"], cfg["origin"]) == (n, e, k, 0)
    return list(map(tuple, cfg["points"]))


def four(n, e, k):
    name = f"{n}{'odd' if e else 'even'}-four.json"
    ps = config_points(name, n, e, k)
    assert len(set(ps)) == len(ps) == k
    for x, y in ps:
        assert type(x) is int and type(y) is int
        assert 0 <= x < n and 0 <= y < n and (x+y)%2 == e
    for a, b in ((1, 0), (0, 1), (1, 1), (1, -1)):
        assert max(Counter(a*x+b*y for x, y in ps).values()) == 2
    fails = sum(area(*t) == 0 for t in combinations(ps, 3))
    assert fails > 0
    print(f"PASS four directions only n={n} e={e} k={k} other collinear triples={fails}")


def from_lean(name, start):
    s = (HERE.parent/"lean"/name).read_text(encoding="utf8")
    region = s.split("def "+start+" : List Point :=", 1)[1].split("]", 1)[0]
    return [tuple(map(int, p)) for p in re.findall(r"\(([0-9]+),([0-9]+)\)", region)]


if __name__ == "__main__":
    points = config_points("23odd.json", 23, 1, 35)
    verify(points)
    verify(config_points("24even.json", 24, 0, 36), 24, 0, 36)
    verify(config_points("25odd.json", 25, 1, 38), 25, 1, 38)
    verify(config_points("26even.json", 26, 0, 39), 26, 0, 39)
    verify(config_points("27even.json", 27, 0, 41), 27, 0, 41)
    verify(config_points("27odd.json", 27, 1, 41), 27, 1, 41)
    verify(config_points("28even.json", 28, 0, 42), 28, 0, 42)
    four(22, 0, 34)
    four(23, 0, 36)
    four(23, 1, 36)
    four(28, 0, 44)
    four(33, 1, 52)
    four(40, 0, 62)
    if (HERE.parent/"lean"/"Board23.lean").exists():
        assert points == from_lean("Board23.lean", "oddColour")
        print("PASS identical odd-colour coordinates in Lean")
        verify(from_lean("Board23.lean", "evenColour"), 23, 0, 35)
        verify(from_lean("Board22.lean", "corners"), 22, 0, 33)
