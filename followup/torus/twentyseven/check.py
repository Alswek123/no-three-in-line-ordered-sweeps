"""Separate checks for the explicit 20 points in CubeWitness.lean.

Python 3.10+, standard library only. Does not verify the universal bound.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
from ast import literal_eval
from hashlib import sha256
import re

ROOT = Path(__file__).resolve().parent
SIZE = 27


def require(ok, message):
    if not ok:
        raise ValueError(message)


def example():
    source = (ROOT / "lean/CubeWitness.lean").read_text(encoding="utf-8")
    terms = re.search(r"def example20 : List Pt := (\[.*?\])", source, re.DOTALL)
    require(terms is not None, "example not found")
    data = literal_eval(terms.group(1))
    require(len(data) == len(set(data)) == 20, "size or duplicate")
    for x, y in data:
        require(all(type(t) == int and 0 <= t < SIZE for t in (x, y)), "coordinate")
    return sorted(data)


def check_lines(S):
    # All primitive steps. Distinct generators of a given subgroup are collapsed.
    vectors = list(product(range(SIZE), repeat=2))
    prim = [(a, b) for a, b in vectors if gcd(a, b, SIZE) == 1]
    groups = {tuple(sorted((i*a % SIZE, i*b % SIZE) for i in range(SIZE)))
              for a, b in prim}
    require(len(prim) == 648 and len(groups) == 36, "generator count")
    lines = set()
    for group in groups:
        require(len(set(group)) == SIZE, "short orbit")
        todo = set(vectors)
        while todo:
            u, v = min(todo)
            pts = frozenset(((a+u) % SIZE, (b+v) % SIZE) for a, b in group)
            require(pts <= todo and pts not in lines, "bad coset")
            todo -= pts
            lines.add(pts)
    require(len(lines) == 972, "line count")
    hist = Counter(len(line.intersection(S)) for line in lines)
    require(max(hist) == 2 and sum(k*v for k, v in hist.items()) == 720, "cap")
    print("Orbits", len(prim), "primitive steps,", len(groups), "directions,", len(lines), "lines")
    print("Occupancies", sorted(hist.items()))


def check_areas(S):
    dets = Counter()
    small = []
    for (x, y), (u, v), (a, b) in combinations(S, 3):
        det = (u-x)*(b-y)-(v-y)*(a-x)
        dets[gcd(SIZE, det)] += 1
        if gcd(3, u-x, v-y, a-x, b-y) == 3:
            small.append(abs(det))
    require(dets == {1: 780, 3: 262, 9: 98}, "determinants")
    require(sorted(small) == [9, 315], "same-residue triples")
    print("Determinant gcd counts", sorted(dets.items()), "across", sum(dets.values()), "triples")


def manifest():
    fp = ROOT / "SHA256SUMS"
    if not fp.is_file():
        return
    for line in fp.read_text("utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        require(ROOT in path.parents, "invalid path")
        require(sha256(path.read_bytes()).hexdigest() == digest, name)
    print("Manifest OK")


if __name__ == "__main__":
    points = example()
    check_lines(points)
    check_areas(points)
    manifest()
    print("PASS explicit example")
