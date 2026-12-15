"""Recreate the two density files, check the records and optionally replay the covers."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from splitvertex import make
from splitnormal import make_edges
from layers import arctan_inv, require, setup

# record, method, slope bins, offset bins, cell denominator, threshold x 1000, first size
RUNS = [
    ('halfspaces', 'halfspaces', 10240, 16384, 2048, 1000, 487278),
    ('triangles', 'triangles', 12288, 16384, 2048, 1000, 739674),
]


def check_record(info, exe, threads, temporary):
    kind, method, n, m, d, goal, points = info
    primary = method == 'triangles'
    if primary:
        payload = make()
        digest = 'efe680c4890167f251dc9f966ebdfb52eff6a757eadf79d29b79be435910d028'
        args = [n, m, d, d, goal, 200]
        name, tag, shift = 'setup', 'round', 18
    else:
        payload = make_edges()
        digest = '4ee1b07b85fa29362f7423074f280c525cf54c32748668bf88c91bdc00e46a61'
        args = [n, m, d, goal, 200]
        name, tag, shift = 'polar', 'step', 17
    require(sha256(payload).hexdigest() == digest, 'input digest')
    lines = (ROOT / (kind + '.txt')).read_text(encoding='ascii').splitlines()
    header = [name, *map(str, args), str(2*n)]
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
    require(score < Fraction(goal, 1000) == 1, 'threshold')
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
    require((6/pi0**2)*Fraction(1000,608) + Fraction(11,100000) < 1, 'retirement')
    with TemporaryDirectory() as folder:
        for info in RUNS:
            check_record(info, getattr(args, info[1]), args.threads, folder)
    if not (args.triangles and args.halfspaces):
        print('Only the supplied executables are replayed. Other checks use the stored records.')


if __name__ == '__main__':
    main()
