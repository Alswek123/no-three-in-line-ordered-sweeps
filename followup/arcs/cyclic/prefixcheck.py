"""Verify the two partitions for order 21, or replay selected jobs.

Without options this checks the stored histograms and their aggregation.
With --executable and --job N rerun one (1-based) job. With --executable
alone rerun every job from both partitions. Full searches can take hours.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from subprocess import check_output

here = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def join(groups, initial):
    """Count the shared prefix once, and sum at later depths."""
    require(len({v[:initial] for v in groups}) == 1, "common prefix")
    return groups[0][:initial] + tuple(
        sum(w) for w in list(zip(*groups))[initial:]
    )


def checked_data():
    one = {(1, t, -1) for t in range(2, 21)} | {(3, -1, -1), (7, -1, -1)}
    two = {(1, t, z) for t in range(2, 7) for z in range(2, 21) if z != t}
    two.update((d, t, z) for d, t, z in one if d != 1 or t >= 7)
    jobs = {}
    for line in (here / "prefixes21.txt").read_text(encoding="ascii").splitlines():
        part, d, t, z, *a = map(int, line.split())
        key = part, d, t, z
        require(len(a) == 20 and min(a) >= 0 and a[0] == 1 and a[-1] == 0, "counts")
        require(key not in jobs, "duplicate job")
        jobs[key] = tuple(a)
    expected = {(part, *job) for part, group in [(1, one), (2, two)] for job in group}
    require(set(jobs) == expected and len(expected) == 127, "incomplete partition")
    merged = {}
    for d, t, _ in sorted(one):
        sub = [jobs[2, d, t, z] for i, j, z in two if (i, j) == (d, t)]
        a = join(sub, 2)
        require(a == jobs[1, d, t, -1], ("disagreement", d, t))
        merged[d, t] = a
    lines = []
    calls = 0
    for d in (1, 3, 7):
        a = join([row for (i, _), row in merged.items() if i == d], 1)
        calls += sum(a)
        lines.append(f"excluded n 21 limit 15 second {d} third -1 counts "
                     + " ".join(map(str, a)))
    require(lines == (here / "twentyone.txt").read_text().splitlines(), "totals")
    require(calls == 12310700152, "call count")
    print("PASS 21 jobs and 106 jobs agree at every depth after merging")
    print("PASS order 21, budget 15, merged search calls", calls)
    return list(jobs.items())


def witness():
    from witnesses import cases
    (x,) = [p for cost, p in cases if len(p) == 21 and cost == 16]
    require(sorted(x) == list(range(21)), "permutation")
    count = 0
    for i, j, k in combinations(range(21), 3):
        d = (j - i) * (x[k] - x[i]) - (k - i) * (x[j] - x[i])
        count += int(d % 3 == d % 7 == 0)
    require(count == 16, "witness")
    print("PASS witness has 16 of 1330 triples vanishing modulo both 3 and 7")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--executable", type=Path)
    parser.add_argument("--job", type=int)
    opts = parser.parse_args()
    jobs = checked_data()
    witness()
    if opts.job is not None:
        require(opts.executable and 1 <= opts.job <= len(jobs), "job or executable")
        jobs = [jobs[opts.job - 1]]
    if opts.executable:
        for (part, d, t, z), a in jobs:
            args = [str(opts.executable.resolve()), "21", "15", str(d), str(t), str(z)]
            result = check_output(args, text=True).split()
            require(result[:10] == f"excluded n 21 limit 15 second {d} third {t} counts".split()
                    and tuple(map(int, result[10:])) == a, ("replay", part, d, t, z))
            print("PASS replay", part, d, t, z, flush=True)


if __name__ == "__main__":
    main()
