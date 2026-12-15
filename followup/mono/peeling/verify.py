"""Rebuild the two interval inputs and check or replay the reverse elimination."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from atominfo import make
from edgeatoms import make_edges
from layers import arctan_inv, require, setup

ROOT = Path(__file__).resolve().parent
N, M, D = 6000, 8192, 1024
MASK = '0'*34 + '1'*38 + '0'*13 + '1'*115


def check_record(kind, exe, threads, temporary):
    primary = kind == 'triangles'
    if primary:
        payload = make()
        digest = '038e55ccd8d94d497f25b30018f5059e0365833321556c2d9fcda898c64b8262'
        args = [N, M, D, 2048, 3000, MASK]
        name, tag, points, shift = 'setup', 'round', 46761, 18
    else:
        payload = make_edges()
        digest = 'fed743c41fe0a062466b65a72c66cae0b5843f86b4321fbe2e7cfb8259aab4f8'
        args = [N, M, D, 3000, MASK]
        name, tag, points, shift = 'edges', 'step', 31019, 17
    require(sha256(payload).hexdigest() == digest, 'input digest')
    lines = (ROOT / (kind + '.txt')).read_text(encoding='ascii').splitlines()
    header = [name, *map(str, args), str(N*MASK.count('1')//len(MASK))]
    require(lines[0].split() == header, 'header')
    visits = peak = 0
    for step, line in enumerate(lines[1:-1], 1):
        data = line.split()
        require(data[0] == tag and int(data[1]) == step, 'round number')
        if primary:
            require(int(data[2]) == D, 'pivot denominator')
        tested, left, value, low, stamp = map(int, data[3 if primary else 2:])
        require(tested == points and 0 <= left < tested, 'remaining cells')
        require(0 <= low <= value and 0 <= stamp < 2**64, 'range')
        peak = max(peak, value)
        visits += tested
        points = left
    require(points == 0 and lines[-1] == f'PASS {len(lines)-2} {visits} {peak}', 'totals')
    score = Fraction(608*peak, 1000*N*2**(2*shift))
    require(score < 3, 'threshold')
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
    factor = 6/pi0**2
    require(factor < Fraction(608, 1000), 'coefficient')
    require(factor*(Fraction(1000, 608) + Fraction(1800, 10**7)) < Fraction(99999, 100000),
            'height allowance')
    require(len(MASK) == 200 and Fraction(2*MASK.count('1'), 3*len(MASK)) == Fraction(51, 100),
            'direction fraction')
    with TemporaryDirectory() as folder:
        for name in ('triangles', 'halfspaces'):
            check_record(name, getattr(args, name), args.threads, folder)
    if not (args.triangles and args.halfspaces):
        print('Only the supplied executables are replayed. Other checks use the stored records.')


if __name__ == '__main__':
    main()
