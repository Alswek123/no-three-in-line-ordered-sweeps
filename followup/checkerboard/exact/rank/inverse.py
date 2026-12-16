"""Regenerate the modular right inverse. No external libraries."""

import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
import moments

P = 10007
T = 178
N = 120


def coefficients(knots, count):
    values = [1] + [0] * (count - 1)
    for a, b, c in knots:
        x = (a + b * T + c * T**2) % P
        for i in range(1, count):
            values[i] = (values[i] + x * values[i - 1]) % P
    return values


def row(x, y):
    t = coefficients(x, 31)
    v = coefficients(y, 33)
    a = coefficients(map(moments.plus, x, y), 60)
    b = coefficients(map(moments.minus, x, y), 60)
    return [*t, *v[1:], *((u + w) % P for u, w in zip(a[3:], b[3:]))]


def invert(rows):
    mat = [r + [int(i == j) for j in range(N)] for i, r in enumerate(rows)]
    det = 1
    for i in range(N):
        j = next(j for j in range(i, N) if mat[j][i])
        if i != j:
            mat[i], mat[j] = mat[j], mat[i]
            det = -det
        a = mat[i][i]
        det = det * a % P
        inv = pow(a, -1, P)
        pivot = [(x * inv) % P for x in mat[i]]
        mat[i] = pivot
        for j in range(N):
            if j == i:
                continue
            k = mat[j][i]
            if k:
                mat[j] = [(x - k * y) % P for x, y in zip(mat[j], pivot)]
    columns = list(zip(*(r[N:] for r in mat)))
    if det != 5732 or len(columns) != N:
        raise ValueError("unexpected determinant or dimension")
    for i, v in enumerate(rows):
        for j, w in enumerate(columns):
            if sum(x * y for x, y in zip(v, w)) % P != int(i == j):
                raise ValueError("inverse check")
    return columns


def render(columns):
    body = ",\n".join("  [" + ",".join(map(str, v)) + "]" for v in columns)
    return (
        "import RankCalc\n\nnamespace Board.Rank\n"
        "/-- Columns of a right inverse modulo 10007. -/\n"
        "def inverse : List (List Nat) := [\n"
        + body
        + "\n]\n\ntheorem size_inv : inverse.length = 120 := by decide +kernel\n"
        "end Board.Rank\n"
    )


def main():
    data, _ = moments.load_table()
    contents = render(invert([row(x, y) for _, x, y in data]))
    if contents != (here / "RankInverse.lean").read_text(encoding="utf8"):
        raise ValueError("different inverse file")
    print("PASS modular determinant 5732 and all 14400 entries of the identity")


if __name__ == "__main__":
    main()
