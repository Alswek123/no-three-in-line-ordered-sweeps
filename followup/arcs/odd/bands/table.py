"""Verify two exact sumset computations and generate the periodic table."""
from pathlib import Path
from divisors import sigma

root = Path(__file__).resolve().parent


def read_rows():
    data = {}
    overlap = 0
    for name, rows in [('sumtest', 30), ('sumsmall', 100)]:
        lines = (root / (name + '.txt')).read_text(encoding='utf8').splitlines()
        assert len(lines) == rows
        for i, line in enumerate(lines, 1):
            m, *ys = map(int, line.split())
            assert m == i and len(ys) == (2*m if name == 'sumtest' else min(2*m, 9))
            for k, y in enumerate(ys, 1):
                if (m, k) in data:
                    overlap += 1
                assert data.setdefault((m, k), y) == y
    print(len(data), 'distinct minima,', overlap, 'shared entries')
    return data


def term(data, k, t):
    r = 1+(k-1) % (2*t)
    return k-r+data[t, r]


def table(data, k):
    active = []
    for t in range(1, max(2*k-2, k*k//4) + 1):
        score = term(data, k, t)
        if score < min([k] + [y for a, y in active if t % (2*a) == a]):
            active.append((t, score))
    return active


def check(data):
    for (m, k), y in data.items():
        assert y == sigma(m, k), (m, k, y, sigma(m, k))
        if k >= m:
            assert y == m
            continue
        terms = [term(data, k, t) for t in range(1, min(max(2*k-2, k*k//4), m)+1) if m % (2*t) == t]
        assert y == min([k, *terms]), (m, k, y, terms)
        if m % 2:
            assert y == min((2*((k-1)//(2*t))+1)*t for t in range(1, m+1) if m % t == 0)
    for k in range(1, 10):
        active = table(data, k)
        for m in range(k, 101):
            assert data[m, k] == min([k] + [y for t, y in active if m % (2*t) == t])
        print(k, ' '.join(f'{t}:{s}' for t, s in active) or '-')
    specimen = {0, 1, 8, 11, 16, 21, 24, 31, 32}
    assert len({(x+y) % 40 for x in specimen for y in specimen if (x+y) % 2 == 0}) == 8
    assert data[20, 9] == 8
    print('PASS overlap, divisor recurrence, periodic reduction, odd order formula, table, and order 40 witness')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    check(read_rows())
