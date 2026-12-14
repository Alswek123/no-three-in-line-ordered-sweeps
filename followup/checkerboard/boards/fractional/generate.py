"""Regenerate a finite primal/dual pair. Requires SciPy, NumPy and SymPy.

Each variable gives the weight per site on one orbit. The optimizer is
used only for candidate supports. All final files can be checked with
check.py using the standard library, without this program or any solver.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
from math import gcd, lcm
from pathlib import Path
import warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import csr_matrix
from sympy import Matrix

warnings.filterwarnings("ignore", category=OptimizeWarning, message="Unrecognized options.*")


def normal(a, b, c):
    s = gcd(a, b, c)
    if a < 0 or a == 0 and b < 0:
        s = -s
    return a//s, b//s, c//s


def solve(A, b):
    values = Matrix(A.tolist()).gauss_jordan_solve(Matrix(b.tolist()))[0]
    if not all(t.is_Rational for t in values):
        raise ValueError("The selected active constraints did not isolate a vertex")
    den = lcm(*(int(t.q) for t in values))
    return den, [int(t*den) for t in values]


class Grid:
    def __init__(self, n, e):
        self.n, self.e = n, e
        self.group = range(8 if n%2 else 4)
        self.sites = [(x, y) for x in range(n) for y in range(n) if (x+y)%2 == e]
        keys = {p: min(self.act(*p, k) for k in self.group) for p in self.sites}
        index = {p: i for i, p in enumerate(sorted(set(keys.values())))}
        self.col = {p: index[keys[p]] for p in self.sites}
        self.size = np.bincount(list(self.col.values()))
        self.lines = {}
        for a, b in ((1, 0), (0, 1), (1, 1), (1, -1)):
            rows = {}
            for (x, y), i in self.col.items():
                rows.setdefault(-a*x-b*y, []).append(i)
            for c, t in rows.items():
                self.lines.setdefault(tuple(sorted(t)), (a, b, c))

    def act(self, x, y, k):
        if k >= 4:
            x = self.n-1-x
        if k%4 >= 2:
            x, y = self.n-1-x, self.n-1-y
        return (y, x) if k%2 else (x, y)

    def price_orbit(self, a, b, c):
        for k in self.group:
            def image(x, y):
                u, v = self.act(x, y, k)
                return a*u+b*v+c
            t = image(0, 0)
            yield normal(image(1, 0)-t, image(0, 1)-t, t)

    def more(self, x):
        support = [(p, x[i]) for p, i in self.col.items() if x[i] > 1e-10]
        add = set()
        for idx, ((a, b), w) in enumerate(support):
            # Only the first positive point on a line needs to detect overload.
            ray = Counter()
            for z in range(idx+1, len(support)):
                (s, t), v = support[z]
                u, r = b-t, s-a
                d = gcd(u, r)
                if u < 0 or u == 0 and r < 0:
                    d = -d
                ray[u//d, r//d] += v
            for (u, r), y in ray.items():
                if y+w > 2.00000001:
                    add.add((u, r, -u*a-r*b))
        before = len(self.lines)
        for a, b, c in sorted(add):
            t = tuple(sorted(i for (u, v), i in self.col.items() if a*u+b*v+c == 0))
            self.lines.setdefault(t, (a, b, c))
        return before < len(self.lines)

    def optimize(self, full):
        while True:
            indices, ptr = [], [0]
            for row in self.lines:
                indices.extend(row)
                ptr.append(len(indices))
            A = csr_matrix((np.ones(len(indices)), indices, ptr), shape=(len(ptr)-1, len(self.size)))
            A.sum_duplicates()
            z = linprog(-self.size, A_ub=A, b_ub=np.full(A.shape[0], 2), method="highs-ds",
                        options={"threads": 1, "primal_feasibility_tolerance": 1e-9,
                                 "dual_feasibility_tolerance": 1e-9})
            if not z.success:
                raise ArithmeticError(z.message)
            if not full or not self.more(z.x):
                break
        i = np.flatnonzero(z.x > 1e-8)
        h = np.flatnonzero(A@z.x > 2-1e-8)
        M = A.astype(np.int64)
        den, qs = solve(M[h][:, i].toarray(), np.full(len(h), 2))
        nums = dict(zip(i, qs))
        entries = [[a, b, nums[t]] for (a, b), t in self.col.items() if t in nums]
        use = np.flatnonzero(z.ineqlin.marginals < -1e-8)
        cols = np.flatnonzero(np.abs(A.T@z.ineqlin.marginals+self.size) < 1e-8)
        ds, weights = solve(M[use][:, cols].T.toarray(), self.size[cols])
        prices = Counter()
        basic = list(self.lines.values())
        for j, w in zip(use, weights):
            for line in self.price_orbit(*basic[j]):
                prices[line] += w
        ds *= len(self.group)
        g = gcd(ds, *prices.values())
        table = [[*r, w//g] for r, w in sorted(prices.items()) if w]
        value = Fraction(sum(t[-1] for t in entries), den)
        if value != Fraction(2*sum(prices.values()), ds):
            raise ValueError("primal/dual mismatch")
        return value, den, entries, ds//g, table

    def generate(self, folder):
        L, d, P, c, V = self.optimize(False)
        T, e, Q, b, W = self.optimize(True)
        obj = dict(n=self.n, e=self.e, pointsDen=e, points=Q, fourDen=c, fourPrices=V)
        if T != L:
            obj.update(fourPoints=P, fourPointsDen=d, allDen=b, allPrices=W)
        def fmt(values):
            if type(values) is int:
                return str(values)
            rows = [json.dumps(values[i:i+4])[1:-1] for i in range(0, len(values), 4)]
            return '[\n    '+',\n    '.join(rows)+'\n  ]'
        target = folder/f"{self.n}-{self.e}.json"
        s = '{\n'+',\n'.join('  "'+k+'": '+fmt(v) for k, v in obj.items())+'\n}\n'
        target.write_bytes(s.encode("ascii"))
        print(self.n, self.e, L, T, L-T, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("first", type=int)
    p.add_argument("last", type=int)
    p.add_argument("folder", type=Path)
    args = p.parse_args()
    args.folder.mkdir(parents=True, exist_ok=True)
    for side in range(args.first, args.last+1):
        for colour in range(1+side%2):
            try:
                Grid(side, colour).generate(args.folder)
            except Exception as exc:
                print("FAILED", side, colour, repr(exc), flush=True)
                raise
