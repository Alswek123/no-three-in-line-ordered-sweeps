"""Check complete block coverage and deterministic agreement with fresh searches.

Without arguments check the bundled transcripts. With CASE and paths to raw
search outputs, check each output, merge disjoint blocks, compare with the
reference and print the totals. --partial allows a proper subset for smoke
tests. A transcript cannot certify the actual traversal without a rerun.
"""
from pathlib import Path
from dataclasses import dataclass
from argparse import ArgumentParser

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Case:
    n: int
    e: int
    k: int
    groups: int
    axes: int
    plus: int
    minus: int
    pairs: int
    raw: int
    total: int
    digest: int

    @property
    def primary(self):
        return not self.axes

    def header(self):
        if self.primary:
            return [f"profiles {self.pairs} {self.total} {self.digest}"]
        return [f"board {self.n} {self.e} target {self.k} groups {self.groups}",
                f"marginals {self.axes} {self.plus} {self.minus}",
                f"projections {self.pairs} {self.raw}",
                f"universe {self.total} digest {self.digest}"]


CASES = {
    "primary22": Case(22, 0, 34, 8192, 0, 0, 0, 1066, 3727980, 3727980, 11776440071201551769),
    "audit22": Case(22, 0, 34, 8192, 3604829, 3980, 340, 1143, 7810053, 3721089, 4203039623085717834),
    "even23": Case(23, 0, 36, 256, 48510, 64, 64, 20, 9444, 9444, 8516029185091077458),
    "odd23": Case(23, 1, 36, 1024, 1057848, 25, 25, 16, 50159, 50159, 13548983346948583080),
    "even28": Case(28, 0, 44, 512, 162131, 7, 64, 12, 41799, 11128, 11465194065620809404),
    "odd33": Case(33, 1, 52, 256, 241353, 1, 1, 1, 34503, 34503, 12044374141897196144),
    "even40": Case(40, 0, 63, 64, 375804, 105, 4, 11, 19207, 19207, 1827046788910967114),
}


def require(condition, diagnostic):
    if not condition:
        raise ValueError(diagnostic)


def footer(c, rows):
    tag = "PARTIAL" if len(rows) < c.groups else ("COMPLETE" if c.primary else "EXCLUDED")
    cols = 2 if c.primary else 4
    return " ".join([tag, str(len(rows))]+[str(sum(r[j] for r in rows.values())) for j in range(cols)])


def read(c, name):
    lines = Path(name).read_text(encoding="utf8").splitlines()
    h = len(c.header())
    require(lines[:h] == c.header() and len(lines) >= h+2, ("header", name))
    rows = {}
    for s in lines[h:-1]:
        tag, *fields = s.split()
        require(tag == ("block" if c.primary else "chunk"), ("record", name, s))
        require(len(fields) == (5 if c.primary else 7) and all(t.isdecimal() for t in fields),
                ("fields", name, s))
        i, *nums = map(int, fields)
        require(0 <= i < c.groups and i not in rows, ("duplicate or out of range", name, i))
        count = 1+(c.total-1-i)//c.groups
        require(nums[0] == count, ("block cardinality", name, i))
        if c.primary:
            _, nodes, peak, digest = nums
            passed = count
        else:
            _, passed, nodes, expanded, peak, digest = nums
            require(passed <= count and expanded <= nodes, ("tree", name, i))
        require(passed <= nodes and peak <= nodes <= passed*peak and digest < 2**64, ("counts", name, i))
        rows[i] = tuple(nums)
    require(lines[-1] == footer(c, rows), ("footer", name, lines[-1]))
    return rows


def merge(c, paths, partial=False):
    rows = {}
    for path in paths:
        chunk = read(c, path)
        require(rows.keys().isdisjoint(chunk.keys()), ("overlapping shards", path))
        rows.update(chunk)
    require(bool(rows), "empty search")
    if not partial:
        require(set(rows) == set(range(c.groups)), "incomplete block coverage")
        require(sum(v[0] for v in rows.values()) == c.total, "incomplete profile coverage")
    return rows


def canonical(c, rows):
    tag = "block" if c.primary else "chunk"
    body = [" ".join(map(str, (tag, i, *rows[i]))) for i in sorted(rows)]
    return "\n".join(c.header()+body+[footer(c, rows)])+"\n"


def verify(key, paths=(), partial=False):
    case = CASES[key]
    ref = HERE/"records"/(key+".txt")
    expected = merge(case, [ref])
    require(canonical(case, expected) == ref.read_text(encoding="utf8"), ("order", key))
    if paths:
        actual = merge(case, paths, partial)
        for i in actual:
            require(actual[i] == expected[i], ("search disagrees", key, i, actual[i], expected[i]))
        print("PASS replay", key, footer(case, actual))
    else:
        print("PASS transcript", key, footer(case, expected))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("case", nargs="?", choices=list(CASES))
    parser.add_argument("logs", nargs="*")
    parser.add_argument("--partial", action="store_true")
    args = parser.parse_args()
    if args.partial and not args.logs:
        parser.error("--partial requires one or more search outputs")
    if args.case:
        verify(args.case, args.logs, args.partial)
    else:
        for key in CASES:
            verify(key)
