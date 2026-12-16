"""Pointwise regression tests. These are distinct from the two continuum checks."""

import json
from fractions import Fraction as F
from pathlib import Path

from complete import require
from construct import Quad, one, solve


def run():
    file = Path(__file__).with_name("pairs.dat")
    total = 0
    for i, line in enumerate(file.read_text(encoding="ascii").splitlines(), 1):
        l, h = json.loads(line)[:2]
        x = max(F(l, 100000), F("0.080977178444118154551037522173"))
        y = F(h, 100000)
        for u in [x, (x + y) / 2, y]:
            for t in [u, 1 - u]:
                no, ends, vertices, edges, masses, cuts = solve(t, i)
                a, b, c, d = ends
                require(no == i and len(edges) <= 30 and cuts > 0, "chart")
                require(
                    a < b < c < d and b - a == Quad(2 * t) and d - c == Quad(2 - 2 * t),
                    "widths",
                )
                require(d * d - c * c + b * b - a * a == Quad(2), "first moment")
                require(
                    d * d * d - c * c * c + b * b * b - a * a * a == Quad(4), "second moment"
                )
                require(
                    sum(masses, Quad(0)) == one and min(masses) > Quad(0), "probabilities"
                )
                total += 1
    print("PASS", total, "exact constructions across", i, "lists including reflections")
    lo = F("0.080977178444118154551037522172")
    invalid = [F(0), F(1), -lo, F(3, 40), F(37, 40), lo, 1 - lo]
    for t in invalid:
        try:
            solve(t)
        except ValueError as e:
            require("Infeasible." in str(e), "rejection reason")
        else:
            raise ValueError("unexpectedly accepted")
    print("PASS", len(invalid), "invalid parameters rejected")


if __name__ == "__main__":
    run()
