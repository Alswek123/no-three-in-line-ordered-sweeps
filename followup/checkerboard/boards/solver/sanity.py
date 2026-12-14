"""Independent small tests of covers, positive controls and transcript handling."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys
from verify_records import HERE, CASES, merge, require, verify

sys.path.insert(0, str(HERE.parent))
from check import area, config_points, from_lean


def prices():
    found = set()
    for row in (HERE/"scores.inc").read_text(encoding="ascii").splitlines():
        n, e, k, t, p, u, v = json.loads(row.rstrip(",").replace("{", "[").replace("}", "]"))
        found.add((n, e, k))
        require(len(p) == n and len(u) == n-e and len(v) == n-((n-1-e)%2), "level sizes")
        for table in (p, u, v):
            require(table == table[::-1] and min(table) >= 0, "price signs or symmetry")
        slacks = [p[i]+p[j]+u[(i+j-e)//2]+v[(j-i+len(v)-1)//2]-t
                  for i in range(n) for j in range(n) if (i+j)%2 == e]
        cost = 2*(2*sum(p)+sum(u)+sum(v))
        require(min(slacks) == 0 and 0 <= cost-t*k < t, "uncovered site or wrong target")
        dual = json.loads((HERE.parent/"fractional"/f"{n}-{e}.json").read_text(encoding="ascii"))
        bound = Fraction(2*sum(y[-1] for y in dual["fourPrices"]), dual["fourDen"])
        require(Fraction(cost, t) == bound, "different LP value")
        print("PASS prices", n, e, "target", k, "unit", t, "vacancy budget", cost-t*k)
    require(found == {(c.n, c.e, c.k) for c in CASES.values()}, "incomplete price set")


def controls():
    samples = {(22, 0, 33): from_lean("Board22.lean", "corners"),
               (23, 0, 35): from_lean("Board23.lean", "evenColour"),
               (23, 1, 35): config_points("23odd.json", 23, 1, 35)}
    for row in (HERE/"known.inc").read_text(encoding="ascii").splitlines():
        if not row.startswith("{"):
            continue
        n, e, pts = json.loads(row.rstrip(",").replace("{","[").replace("}","]"))
        points = list(map(tuple, pts))
        key = n, e, len(points)
        if key == (23, 1, 34):
            samples[key] = points
        require(points == samples[key], "source coordinates")
    hits = Counter()
    text = (HERE/"records"/"controls.txt").read_text(encoding="ascii")
    require(text.splitlines()[-1] == "OK", "control footer")
    for row in text.splitlines():
        if not row:
            continue
        if "," not in row:
            if len(row.split()) == 4 and row[0].isdecimal():
                n, e, k, _ = map(int, row.split())
            continue
        pts = [tuple(map(int, part.split(","))) for part in row.split()]
        require(len(pts) == len(set(pts)) == k == len(samples[n, e, k]), "point count")
        require(all(0 <= x < n and 0 <= y < n and (x+y)%2 == e for x, y in pts), "point colour")
        require(sum(area(*q) > 0 for q in combinations(pts, 3)) == comb(k, 3), "triple")
        for index in (lambda x,y: x, lambda x,y: y, lambda x,y: x+y, lambda x,y: x-y):
            require(Counter(index(*p) for p in pts) == Counter(index(*p) for p in samples[n,e,k]),
                    "control did not recover requested marginals")
        hits[n, e, k] += 1
    require(hits == {(22, 0, 33): 4, (23, 0, 35): 2, (23, 1, 34): 2, (23, 1, 35): 2}, "controls missing")
    print("PASS ten positive searches, all determinants and line populations")


def negative():
    key = "even40"
    rows = (HERE/"records"/(key+".txt")).read_text(encoding="ascii").splitlines()
    c = CASES[key]
    i = len(c.header())
    with TemporaryDirectory() as temp:
        trial = Path(temp)/"test.txt"
        def reject(name, altered):
            trial.write_bytes(("\n".join(altered)+"\n").encode("ascii"))
            try:
                verify(key, [trial])
            except ValueError:
                print("PASS rejected", name)
                return
            raise ValueError("Accepted "+name)
        reject("omitted block", rows[:i]+rows[i+1:])
        reject("repeated block", rows[:i]+rows[i:i+1]+rows[i:])
        partial = rows.copy()
        partial[i] = partial[i].rsplit(" ", 1)[0]+" 0"
        require(partial != rows, "test fault")
        reject("changed digest", partial)
        labels = rows.copy()
        labels[0] = "board 40 0 target 64 groups 64"
        reject("wrong target", labels)
        ref = HERE/"records"/(key+".txt")
        try:
            merge(c, [ref,ref])
        except ValueError:
            print("PASS rejected overlapping shards")
            return
        raise ValueError("Accepted overlapping shards")


if __name__ == "__main__":
    prices()
    controls()
    negative()
