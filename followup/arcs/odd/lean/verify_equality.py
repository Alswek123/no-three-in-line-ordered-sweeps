"""Fresh build including the complete equality classification and a kernel replay."""
import os, re, sys
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory
from contextlib import nullcontext

root = Path(__file__).resolve().parent
mods = ('OddDegree', 'OddSpace', 'OddLines', 'OddRank', 'OddLower', 'OddMinimal', 'OddUpper', 'OddPencil', 'OddPole', 'OddConcurrent', 'OddCompatible', 'OddCount', 'OddCover', 'OddReduction', 'OddQuadratic', 'OddSquare', 'OddShape', 'OddContradiction', 'OddDirection', 'OddAffine', 'OddProjective', 'OddFrame', 'OddIncidence', 'OddProjectiveLower', 'OddParabola', 'OddSharp', 'OddDual', 'OddSecants', 'OddEquivalence', 'OddSubspaces', 'OddStandard', 'LargeJets', 'LargeSeparate', 'LargeFatDimension', 'LargeBezout', 'LargeTangent', 'LargeSwitch', 'LargeDerivatives', 'LargePerfect', 'LargePolar', 'LargeZeros', 'LargeAlmost', 'LargeGauss', 'LargeImage', 'LargeDual', 'LargeLift', 'LargeContact', 'LargeSubst', 'LargeSimple', 'LargeFlat', 'LargeBranch', 'LargeContactBound', 'LargeDrop', 'LargeVertical', 'LargePoles', 'LargePair', 'LargeFit', 'LargeWitness', 'LargeFactors', 'LargeSingular', 'LargeDen', 'LargeDenSquare', 'LargeOrdinary', 'LargeFlips', 'LargeOrdinaryRoot', 'LargeRegular', 'LargeAbundant', 'LargeForced', 'LargeAtContact', 'LargeDualEquation', 'LargeDescend', 'LargeCentered', 'LargePad', 'LargeAffine', 'LargeGeometry', 'LargeToggle', 'LargeEligible', 'LargeTight', 'LargeConic', 'LargeSparse', 'LargeOffset', 'LargeSpacing', 'LargeNear', 'LargeProjectivity', 'LargeAxes', 'LargeRotate', 'LargeNormalize', 'LargeMapped', 'LargeMinimum', 'LargeStandard', 'TripleMoments', 'TripleBound', 'TripleConic', 'TripleExterior', 'TripleGraph', 'TriplePick', 'TripleGreedy', 'TripleFamily', 'TripleRealize', 'TripleMinimum', 'TripleAffine', 'TripleLeast', 'TripleModels', 'EqCubic', 'EqHub', 'EqNodes', 'EqLocal', 'EqQuartet', 'EqLarge', 'EqProjective', 'EqArc', 'EqTangent', 'EqConic', 'EqFull', 'EqExternal', 'EqClassification', 'TinyFrequency', 'TinyTrace', 'TinyFactors', 'TinyPermutation', 'TinySigns', 'TinyClose', 'TinyFrame', 'TinyIncidence', 'TinyGraph', 'TinyCoordinate', 'TinyClean', 'TinyOne', 'TinyChart', 'TinyTwo', 'TinyNineSum', 'TinyNine', 'TinyCost', 'TinyCover', 'TinyEnds', 'TinyThree', 'TinyJoins', 'TinyFew', 'TinyTriples', 'TinyDichotomy', 'TinyTranslate', 'TinySides', 'TinyVertical', 'TinyConcurrent', 'TinyAxes', 'TinyAvoid', 'TinyRoots', 'TinyCosets', 'TinyZoom', 'TinySupports', 'TinyConic', 'TinyClassification')


def main():
    # Optional persistent output must be a new directory. No previous object
    # file is accepted on either route.
    if len(sys.argv) >= 3 and sys.argv[-2] == '--out':
        output = Path(sys.argv[-1]).resolve()
        del sys.argv[-2:]
        output.mkdir()
        folder = nullcontext(str(output))
    else:
        folder = TemporaryDirectory(dir=root, prefix='build-')
    with folder as d:
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join([d, *(
            str(Path(v).resolve()) for v in env.get('LEAN_PATH', '').split(os.pathsep) if v and Path(v).resolve()!=root)])
        env['LEAN_NUM_THREADS'] = '1'

        def execute(*args):
            proc = run(['lean', '-j', '1', '-s', '16384', *args], cwd=d, env=env,
                       text=True, encoding='utf-8', capture_output=True)
            print(proc.stdout, end='', flush=True)
            if proc.stderr:
                print(proc.stderr, end='', flush=True)
            proc.check_returncode()
            if proc.stderr or re.search(r'(?i)panic|warning:|error:',proc.stdout):
                raise RuntimeError('unexpected diagnostic, review logs')
            return proc.stdout

        for mod in (*mods, 'KernelEquality'):
            name = mod + '.lean'
            if mod!='KernelEquality' and re.search(r'\b(unsafe|axiom|native_decide|sorry|admit)\b',(root/name).read_text(encoding='utf8')):
                raise RuntimeError('review proof source '+name)
            copyfile(root / name, Path(d) / name)
        execute('--version')
        if sys.argv[1:] == ['--modules']:
            for mod in mods:
                print('Checking', mod, flush=True)
                execute('-o', mod + '.olean', mod + '.lean')
            starts = [0] + [mods.index(m) for m in (
                'EqConic', 'EqFull', 'TinyIncidence', 'TinyGraph', 'TinyClean', 'TinyRoots')]
            stops = starts[1:] + [len(mods)]
            assert starts == sorted(set(starts))
            report = ''
            declarations = skipped = 0
            for a, b in zip(starts, stops):
                block = execute('--run', 'KernelEquality.lean', 'part', str(a), str(b))
                if f'PASS kernel block {mods[a]} through {mods[b-1]}' not in block:
                    raise RuntimeError('missing block')
                counts = re.search(r'Local modules (\d+), kernel declarations (\d+), '
                                   r'unsafe/partial compiler auxiliaries skipped (\d+)', block)
                if not counts or int(counts[1]) != b - a:
                    raise RuntimeError('missing modules')
                declarations += int(counts[2])
                skipped += int(counts[3])
                report += block
            targets = re.findall(r'^Replayed ([^,]+),', report, re.M)
            expected = re.findall(r'`(OddSecants[.a-zA-Z_0-9]+)',
                                  (Path(d) / 'KernelEquality.lean').read_text(encoding='utf8'))
            if len(set(targets)) != 198 or sorted(targets) != sorted(expected):
                raise RuntimeError('incomplete target list')
            print(f'Local modules {len(mods)}, kernel declarations {declarations}, '
                  f'unsafe/partial compiler auxiliaries skipped {skipped}')
            success = 'PASS kernel replay of BBFT Conjecture 11, full point equality, the growing range and triples'
            print(success)
            report += success
        elif len(sys.argv) == 1:
            from single_equality import source
            print(f'Joining {len(mods)} sources and checking the single-file version', flush=True)
            (Path(d) / 'EqualityJoined.lean').write_bytes(source().encode('utf-8'))
            execute('-o', 'EqualityJoined.olean', 'EqualityJoined.lean')
            report = execute('--run', 'KernelEquality.lean', 'joined')
        else:
            sys.exit('Usage: python -B -S verify_equality.py [--modules] [--out NEW_FOLDER]')
        if report.count('Replayed OddSecants.') != 198 or 'PASS kernel replay' not in report:
            raise RuntimeError('incomplete audit')


if __name__ == '__main__':
    main()
