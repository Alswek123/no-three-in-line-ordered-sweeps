"""Recreate exact inputs and check the certificates. Geometric replay needs C++."""
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from cet import make_edges
from ctv import make_vertices
from cparity import check, require, Q
from solid import setup, basic, extra, tail

ROOT = Path(__file__).resolve().parent
WEIGHTS = ROOT / 'weights.txt'
D = 2048
M = 32768
E = F(1, 10**8)
RHO = F(8, 10**5)
KAPPA = F(7, 10**5)


def arithmetic():
    def atan(k, n):
        return sum(F((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(n))

    pi0 = F(3141592, 10**6)
    require(16*atan(5, 6)-4*atan(239, 3) > pi0, 'Machin lower bound')
    require(F(2, 3)*(1-F(7, 40)) == F(11, 20), 'direction density')
    # Extra height ranges. The mixed and odd-odd terms are bounded separately.
    require(8*F(4, 5)**2 + 4 <= 2*6, 'full direction coefficient')
    upper = 6/pi0**2 * (F(1000, 608) + 4*15**2*2*3*E)
    require(upper < F(999914, 10**6) < 1-RHO-F(5, 10**6), 'risk')
    require(0 < KAPPA < RHO < 1, 'exponents')
    print('PASS 11/20, pair risk coefficient <=', upper, '< 999914/1000000')


def checksums():
    sums = ROOT / 'SHA256SUMS'
    if sums.exists():
        for row in sums.read_text('utf-8').splitlines():
            digest, name = row.split('  ', 1)
            file = (ROOT / name).resolve()
            require(ROOT in file.parents and file.is_file(), name)
            require(sha256(file.read_bytes()).hexdigest() == digest, name)
        print('PASS SHA256SUMS')


def replay(name, exe, threads, tmp):
    first = name == 'halfspaces'
    if first:
        payload = make_edges(WEIGHTS)
        digest = '86455ade0b42e3a9fc44809f842c8c1e54d53e2a465f503b54e19d0cbc90d99e'
        n, bottom, points, b = 11200, 1960, 243734, 17
        header, line = 'residue', 'step'
    else:
        payload = make_vertices(WEIGHTS)
        digest = 'd6c8a69484fdd03d9cb85d45a093d27e1f5559d9e893259b17036d3526031cae'
        n, bottom, points, b = 12000, 2100, 537503, 18
        header, line = 'strips', 'round'
    require(sha256(payload).hexdigest() == digest, name+' input')
    require(F(bottom, n) == F(7, 40), 'slope threshold')
    args = list(map(str, (n, M, D, 750, bottom)))
    rows = (ROOT / (name+'.txt')).read_text('ascii').splitlines()
    require(rows[0].split() == [header, *args, str(2*(n-bottom))], 'header')
    visits = peak = 0
    for i, row in enumerate(rows[1:-1], 1):
        tokens = row.split()
        require(tokens[0] == line and int(tokens[1]) == i, 'round number')
        if not first:
            require(int(tokens[2]) == D, 'pivot size')
        old, left, score, low, stamp = map(int, tokens[2 if first else 3:])
        require(old == points and 0 <= left < old, 'cell count')
        require(0 <= low <= score and 0 <= stamp < 2**64, 'bounds')
        visits += old
        peak = max(peak, score)
        points = left
    require(not points and rows[-1] == f'PASS {len(rows)-2} {visits} {peak}', 'totals')
    bound = F(608*peak, 1000*n*2**(2*b))
    require(bound < F(3, 4), 'angular threshold')
    print(name, digest, rows[-1], 'score <=', bound, '< 3/4', flush=True)
    if exe:
        path = Path(tmp) / (name + '.dat')
        path.write_bytes(payload)
        cmd = [str(Path(exe).resolve()), str(path), str(threads), *args]
        out = run(cmd, check=True, text=True, capture_output=True)
        require([s.split(' cost ')[0] for s in out.stdout.splitlines()] == rows,
                'geometry mismatch')
        print('PASS', name, 'complete geometric replay', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--halfspaces')
    parser.add_argument('--strips')
    parser.add_argument('--threads', type=int, default=8)
    parser.add_argument('--only', choices=['halfspaces', 'strips'])
    args = parser.parse_args()
    require(1 <= args.threads <= 64, 'thread count')
    require(not (args.only == 'strips' and args.halfspaces or
                 args.only == 'halfspaces' and args.strips), 'inconsistent replay options')
    checksums()
    arithmetic()
    source = setup()
    basic(source)
    require(tail(source) < 15*Q, 'all slopes')
    require(extra(source, 16) < 10**9, 'finite capacities')
    check(WEIGHTS)
    with TemporaryDirectory() as temp:
        for name in ['halfspaces', 'strips']:
            if args.only and args.only != name:
                continue
            replay(name, getattr(args, name), args.threads, temp)
    if not (args.halfspaces and args.strips):
        print('Geometric replay is performed only for supplied executables.')
