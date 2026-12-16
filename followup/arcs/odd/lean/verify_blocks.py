"""Fresh build of consecutive blocks of even line counts and a kernel replay."""
import os, re
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
mods = ('OddDegree', 'OddSpace', 'OddLines', 'OddRank', 'OddLower', 'OddMinimal', 'OddUpper', 'OddPencil', 'OddPole', 'OddConcurrent', 'OddCompatible', 'OddCount', 'OddCover', 'OddReduction', 'OddQuadratic', 'OddSquare', 'OddShape', 'OddContradiction', 'OddDirection', 'OddAffine', 'OddProjective', 'OddFrame', 'OddIncidence', 'OddProjectiveLower', 'OddParabola', 'OddSharp', 'OddDual', 'OddSecants', 'OddEquivalence', 'OddSubspaces', 'OddStandard', 'LargeJets', 'LargeSeparate', 'LargeFatDimension', 'LargeBezout', 'LargeTangent', 'LargeSwitch', 'LargeDerivatives', 'LargePerfect', 'LargePolar', 'LargeZeros', 'LargeAlmost', 'LargeGauss', 'LargeImage', 'LargeDual', 'LargeLift', 'LargeContact', 'LargeSubst', 'LargeSimple', 'LargeFlat', 'LargeBranch', 'LargeContactBound', 'LargeDrop', 'LargeVertical', 'LargePoles', 'LargePair', 'LargeFit', 'LargeWitness', 'LargeFactors', 'LargeSingular', 'LargeDen', 'LargeDenSquare', 'LargeOrdinary', 'LargeFlips', 'LargeOrdinaryRoot', 'LargeRegular', 'LargeAbundant', 'LargeForced', 'LargeAtContact', 'LargeDualEquation', 'LargeDescend', 'LargeCentered', 'LargePad', 'LargeAffine', 'LargeGeometry', 'LargeToggle', 'LargeEligible', 'LargeTight', 'LargeConic', 'LargeSparse', 'LargeOffset', 'LargeSpacing', 'LargeNear', 'LargeProjectivity', 'LargeAxes', 'LargeRotate', 'LargeNormalize', 'LargeMapped', 'LargeMinimum', 'LargeStandard', 'TripleMoments', 'TripleBound', 'TripleConic', 'TripleExterior', 'TripleGraph', 'TriplePick', 'TripleGreedy', 'TripleFamily', 'TripleRealize', 'TripleMinimum', 'TripleAffine', 'TripleLeast', 'TripleModels', 'StepBounds', 'StepPolarity', 'StepContact', 'StepDistance', 'StepAvoid', 'StepExtend', 'StepRealize', 'StepPair', 'StepAffine', 'StepMap', 'StepProximity', 'StepArithmetic', 'StepStability', 'StepFrontier', 'StepLower', 'StepLines', 'StepStandard', 'StepMod', 'StepQuadratic', 'StepCeiling', 'StepRoof', 'StepOptimal', 'StepLayers', 'StepDichotomy', 'StepInternal', 'StepTopBuild', 'StepEdge', 'StepTransfer', 'StepUnified', 'StepExtremal', 'StepEdgeStandard', 'StepThree', 'SplitLine', 'BandCount', 'BandCross', 'BandLimit', 'BandCarrier', 'SplitOnAxis', 'FlankLine', 'FlankFlags', 'FlankProject', 'AxisField', 'AxisRays', 'AxisExternal', 'AxisCyclic', 'AxisSums', 'SplitLoss', 'SplitChange', 'AxisMove', 'AxisTransport', 'FlankTotal', 'FlankRays', 'FlankPick', 'BandParams', 'FlankBuild', 'FlankForce', 'BandShape', 'BandSeed', 'BandGrow', 'BandMinimum', 'SplitMixed', 'FlankFallback', 'FlankMinimum', 'AxisCriterion', 'BandStandard', 'AxisStandard')


def main():
    with TemporaryDirectory(dir=root, prefix='build-') as d:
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

        for mod in (*mods, 'KernelBlocks'):
            name = mod + '.lean'
            if mod!='KernelBlocks' and re.search(r'\b(unsafe|axiom|native_decide|sorry|admit)\b',(root/name).read_text(encoding='utf8')):
                raise RuntimeError('review proof source '+name)
            copyfile(root / name, Path(d) / name)
        execute('--version')
        for mod in mods:
            print('Checking', mod, flush=True)
            execute('-o', mod + '.olean', mod + '.lean')
        report = execute('--run', 'KernelBlocks.lean')
        if report.count('Replayed OddSecants.Larger.') != 276 or 'PASS kernel replay' not in report:
            raise RuntimeError('incomplete audit')


if __name__ == '__main__':
    main()
