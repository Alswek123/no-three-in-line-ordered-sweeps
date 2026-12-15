"""Recompute the finite tests. Optionally pass the path to the C++ executable."""
from ast import literal_eval
from math import comb
from pathlib import Path
import re
from subprocess import run
from sys import argv, executable

here = Path(__file__).resolve().parent
counts = {
    11: [1, 2, 15, 21, 21, 5, 2, 1, 1],
    13: [1, 3, 26, 80, 181, 110, 27, 2, 2, 1, 1],
    17: [1, 4, 74, 733, 5441, 17633, 21064, 6814, 629, 15, 4, 1, 1, 1, 1],
    19: [1, 5, 117, 1768, 20361, 115492, 280104, 235320, 55708, 2733, 83, 5, 4, 1, 1, 1, 1],
}


def python_test(name):
    text = run([executable, '-B', '-S', name+'.py'], check=True, cwd=here,
               stdout=-1, encoding='utf8').stdout
    known = (here/(name+'.txt')).read_text('utf8')
    norm = lambda s: re.sub(r' visits=\d+', '', s.strip())
    assert norm(known) == norm(text)
    return text


def compare_layers(q, seq):
    assert seq == list(enumerate(counts[q], start=4))
    assert seq[-1][0] == q+1


def cpp_check(binary, q):
    text = run([binary, str(q)], check=True, cwd=here, stdout=-1, encoding='utf8').stdout
    assert f'COMPLETED q={q} cap={q-2} arc=5..{q+1} ' in text
    compare_layers(q, [(int(k), int(a)) for k, a in
                       re.findall(r'^k=\s*(\d+) frames=\d+ arcs=(\d+)', text, re.M)])
    print(f'PASS C++ lower bound at order {q}', flush=True)


def control(binary, q):
    # A larger budget should find an example. Independently recount from scratch.
    ret = run([binary, str(q), '5', str(q+1), str(q-1)], cwd=here,
              stdout=-1, encoding='utf8')
    assert ret.returncode == 2
    pts = [tuple(map(int, t)) for t in re.findall(r'\[(\d+),(\d+),(\d+)\]', ret.stdout)]
    assert len(pts) == q+3
    dual = [(x, y, 1) for x in range(q) for y in range(q)]
    dual += [(1, y, 0) for y in range(q)] + [(0, 1, 0)]
    assert set(pts) <= set(dual) and len(set(pts)) == q+3
    occ = [sum((x*a+y*b+z*c) % q == 0 for x, y, z in pts) for a, b, c in dual]
    assert sum(comb(s, 2) for s in occ) == comb(q+3, 2)
    assert sum(s % 2 for s in occ) == 3*q-7
    print(f'PASS C++ positive control at order {q}', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    profile = python_test('profiles')
    assert re.findall(r'profiles=(\d+) retained=(\d+)', profile) == [
        (str(n), str(t)) for n, t in zip((38, 17, 13, 2, 55, 22, 15, 0), (0, 0, 0, 2, 0, 0, 0, 0))]
    assert profile.count('j=2 on_line=(1, 3, 0, 0)') == 2
    for row in ('(1, 4, 0, 1)', '(1, 7, 0, 0)'):
        assert f'total={row}' in profile
    print('PASS integer profiles, two survivors addressed in the paper', flush=True)
    ex = python_test('examples')
    assert ex.count('conic with two points') == 13 and ex.count('three sides') == 2
    print('PASS construction tests over 13 fields', flush=True)
    tiny = python_test('tiny_triples').splitlines()
    assert len(tiny) == 3
    for row, case in zip(tiny, ('7 triples', '9 triples', '9 joint')):
        assert row.startswith('q '+case+' visits')
        visits = literal_eval(row[row.index('['):])
        assert visits[0] == 0 and visits[-1] == 1
        print('PASS order', case, 'nodes', sum(visits), flush=True)
    arcs = python_test('parity')
    for q in (11, 13):
        rows = re.findall(rf'^q={q} k=(\d+) arcs=(\d+) visits=(\d+)', arcs, re.M)
        assert f'Exhausted all arc layers for q={q} cost at most {q-2}' in arcs
        compare_layers(q, [(int(k), int(a)) for k, a, _ in rows])
        print('PASS Python lower bound at order', q, 'arc classes', sum(counts[q]), flush=True)
    if len(argv) > 1:
        binary = Path(argv[1]).resolve(strict=True)
        for q in (11, 13):
            control(binary, q)
        for q in (map(int, argv[2:]) if len(argv)>2 else (11, 13)):
            if q not in counts:
                raise ValueError('supported orders 11, 13, 17, 19')
            cpp_check(binary, q)
