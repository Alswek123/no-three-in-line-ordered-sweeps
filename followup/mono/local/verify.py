"""Recreate both density inputs, check the records and optionally replay the covers."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / 'peeling'))
from atominfo import make
from edgeatoms import make_edges
from layers import arctan_inv, require, setup

# record, method, slope bins, offset bins, cell denominator, threshold x 1000, first size
RUNS = [
    ('height50', 'halfspaces', 16384, 32768, 4096, 5000, 483184),
    ('height52', 'halfspaces', 8192, 16384, 2048, 5200, 121870),
    ('height52tri', 'triangles', 10240, 16384, 2048, 5200, 184996),
]


def check_record(info, exe, threads, temporary):
    kind, method, n, m, d, goal, points = info
    primary = method == 'triangles'
    if primary:
        payload = make()
        digest = '038e55ccd8d94d497f25b30018f5059e0365833321556c2d9fcda898c64b8262'
        args = [n, m, d, d, goal, '1']
        name, tag, shift = 'setup', 'round', 18
    else:
        payload = make_edges()
        digest = 'fed743c41fe0a062466b65a72c66cae0b5843f86b4321fbe2e7cfb8259aab4f8'
        args = [n, m, d, goal, '1']
        name, tag, shift = 'edges', 'step', 17
    require(sha256(payload).hexdigest() == digest, 'input digest')
    lines = (ROOT / (kind + '.txt')).read_text(encoding='ascii').splitlines()
    header = [name, *map(str, args), str(n)]
    require(lines[0].split() == header, 'header')
    visits = peak = 0
    for step, line in enumerate(lines[1:-1], 1):
        data = line.split()
        require(data[0] == tag and int(data[1]) == step, 'round number')
        if primary:
            require(int(data[2]) == d, 'pivot denominator')
        tested, left, value, low, stamp = map(int, data[3 if primary else 2:])
        require(tested == points and 0 <= left < tested, 'remaining cells')
        require(0 <= low <= value and 0 <= stamp < 2**64, 'range')
        peak = max(peak, value)
        visits += tested
        points = left
    require(points == 0 and lines[-1] == f'PASS {len(lines)-2} {visits} {peak}', 'totals')
    score = Fraction(608*peak, 1000*n*2**(2*shift))
    require(score < Fraction(goal, 1000) <= Fraction(26, 5), 'threshold')
    if kind == 'height50':
        exact = Fraction(6*peak, n*2**(2*shift))/Fraction(3141592, 10**6)**2
        require(exact < Fraction(49995, 10000), 'height coefficient')
        require(Fraction(49995, 50000) == 1-Fraction(1, 10000), 'local exponent')
        print('upper bound for coefficient using pi', exact)
    print(kind, digest, lines[-1], 'bound', score, flush=True)
    if exe:
        path = Path(temporary) / (kind + '.dat')
        path.write_bytes(payload)
        cmd = [str(Path(exe).resolve()), str(path), str(threads), *map(str, args)]
        result = run(cmd, check=True, text=True, capture_output=True)
        got = [row.split(' cost ')[0] for row in result.stdout.splitlines()]
        require(got == lines, kind + ' geometric replay')
        print('PASS', kind, 'all rounds replayed', flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--triangles')
    parser.add_argument('--halfspaces')
    parser.add_argument('--threads', type=int, default=8)
    args = parser.parse_args()
    require(1 <= args.threads <= 64, 'thread count')
    setup()
    pi0 = 16*arctan_inv(5, 6)-4*arctan_inv(239, 3)
    require(pi0 > Fraction(3141592, 10**6), 'circle constant')
    require(6/pi0**2 < Fraction(608, 1000), 'coefficient')
    require(Fraction(26, 5)/2 < Fraction(11, 4) < 3, 'retirement and tuple length')
    with TemporaryDirectory() as folder:
        for info in RUNS:
            check_record(info, getattr(args, info[1]), args.threads, folder)
    if not (args.triangles and args.halfspaces):
        print('Only the supplied executables are replayed. Other checks use the stored records.')


if __name__ == '__main__':
    main()
