"""Check the two split prices directly and obtain the LP value independently."""
from fractions import Fraction
from pathlib import Path
import sys
import json
import re

HERE = Path(__file__).resolve().parent


def read_price_table(text, name):
    rhs = text.split("def "+name+" : Sheet :=", 1)[1].split("⟩", 1)[0]
    rows = re.findall(r"\[([^\[\]]*)\]", rhs)
    if len(rows) != 4:
        raise ValueError("four arrays expected")
    out = []
    for row in rows:
        w = {}
        for pair in row.strip().split("),"):
            if not pair.strip():
                continue
            a, b = map(int, pair.strip(" \r\n()").split(","))
            if a in w or b < 0:
                raise ValueError("price")
            w[a] = b
        out.append(w)
    return out


def verify():
    text = (HERE.parent/"lean"/"Board40.lean").read_text(encoding="utf8")
    for e, group in enumerate(("even", "odd")):
        for suffix, scale, h, limit in (("Low", 313, -23, 19718), ("High", 290, 23, 18292)):
            w = read_price_table(text, group+suffix)
            if 2*sum(sum(t.values()) for t in w) != limit:
                raise ArithmeticError("wrong bill")
            slacks = []
            for x in range(40):
                for y in range(e ^ (x%2), 40, 2):
                    probe = (x-y == 32 if e == 0 else x+y == 7)
                    c = sum(t.get(i, 0) for t, i in zip(w, (x, y, x+y, x-y)))
                    slacks.append(c-scale-h*probe)
            if len(slacks) != 800 or min(slacks) < 0:
                raise ArithmeticError("wrong coverage")
            print("PASS", group, suffix, "bill", limit, "tight", slacks.count(0))
    low = Fraction(313*63-19718, 23)
    high = Fraction(18292-290*63, 23)
    if not 0 < low < high < 1:
        raise ArithmeticError("no exclusion")
    print("PASS interval for a single integral line at mass >=63", low, high)
    sys.path.insert(0, str(HERE))
    from fractional.check import check
    _, values = check(HERE/"fractional"/"40-0.json")
    if values != (Fraction(10146, 161),)*2:
        raise ArithmeticError("wrong LP value")
    data = json.loads((HERE/"40even-four.json").read_text(encoding="ascii"))
    pts = set(map(tuple, data["points"]))
    if len(pts) != 62 or not all(0 <= x < 40 and 0 <= y < 40 and (x+y)%2 == 0 for x, y in pts):
        raise ValueError("witness")
    from collections import Counter
    for a, b in ((1, 0), (0, 1), (1, 1), (1, -1)):
        if max(Counter(a*x+b*y for x,y in pts).values()) > 2:
            raise ValueError("witness overload")
    print("PASS exact four-direction integer maximum 62")


if __name__ == "__main__":
    verify()
