"""Exact finite primal/dual checks with no LP package. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def require(q, error):
    if not q:
        raise ValueError(error)


def total(lines, den, cells, four):
    """A line is a*x+b*y+c=0 with price w/den."""
    require(type(den) is int and den > 0, "price denominator")
    for a, b, c, w in lines:
        require(all(type(t) is int for t in (a, b, c, w)), "non-integral code")
        require((a or b) and w >= 0, "invalid price")
        if four:
            require(a*b == 0 or abs(a) == abs(b), "unexpected direction")
    for x, y in cells:
        price = sum(w for a, b, c, w in lines if a*x+b*y+c == 0)
        require(price >= den, ("uncovered", x, y, price, den))
    return Fraction(2*sum(v[-1] for v in lines), den)


def mass(points, den, cells, four):
    require(type(den) is int and den > 0, "weight denominator")
    P = {}
    for x, y, v in points:
        require(all(type(t) is int for t in (x, y, v)), "non-integral code")
        require((x, y) in cells and (x, y) not in P and 0 < v <= 2*den, "invalid site")
        P[x, y] = v
    for a, b in ((1, 0), (0, 1), (1, 1), (1, -1)):
        amounts = Counter()
        for (x, y), v in P.items():
            amounts[a*x+b*y] += v
        require(max(amounts.values()) <= 2*den, "primary line overloaded")
    if not four:
        # Every line with >= 2 occupied sites passes through an occupied pivot.
        for (x, y), v in P.items():
            rays = Counter()
            for (s, t), w in P.items():
                if (x, y) == (s, t):
                    continue
                a, b = x-s, y-t
                d = gcd(a, b)
                if a < 0 or a == 0 and b < 0:
                    d = -d
                rays[a//d, b//d] += w
            require(v+max(rays.values(), default=0) <= 2*den, ("overload", x, y))
    return Fraction(sum(P.values()), den)


def check(path):
    d = json.loads(path.read_text(encoding="ascii"))
    n, e = d["n"], d["e"]
    require(type(n) is int and type(e) is int and n >= 1 and e in (0, 1), "type")
    require(path.name == f"{n}-{e}.json", "identity")
    cells = {(x, y) for x in range(n) for y in range(n) if (x+y)%2 == e}
    lop = mass(d["points"], d["pointsDen"], cells, False)
    upl = total(d["fourPrices"], d["fourDen"], cells, True)
    if "fourPoints" in d:
        lol = mass(d["fourPoints"], d["fourPointsDen"], cells, True)
        upp = total(d["allPrices"], d["allDen"], cells, False)
        require(lop == upp < lol == upl, (path.name, lop, upp, lol, upl))
    else:
        require(lop == upl, (path.name, lop, upl))
    print(f"PASS {n:2} {e}  four {str(upl):>12}  all {str(lop):>12}  difference {upl-lop}")
    return (n, e), (upl, lop)


if __name__ == "__main__":
    last = 145
    required = {(n, e) for n in range(2, last+1) for e in range(1+n%2)}
    require({p.name for p in HERE.glob("*.json")} ==
            {f"{n}-{e}.json" for n, e in required}, "missing or extra file")
    results = dict(check(HERE/f"{n}-{e}.json") for n, e in sorted(required))
    require(results.keys() == required, "coverage")
    strict = {(n, 0) for n in [12, 14, 15, 17, 19, 20, 23, 24, 25, 31, 33]}
    require({k for k, (a, b) in results.items() if a > b} == strict, "strict cases")
    require({k for k, (a, b) in results.items() if int(a) > int(b)} == {(14, 0)},
            "changed floors")
    print("PASS side lengths 2 to", last, "representatives", len(results))
    print("PASS only floor change at side 14")
    require((40, 0) in results and results[40, 0] == (Fraction(10146, 161),)*2, "40")
    print("PASS equalities", sum(a == b for a, b in results.values()),
          "strict comparisons", sum(b < a for a, b in results.values()))
