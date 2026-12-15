"""Build the complete chain in a new directory with Lean 4.19 and Mathlib."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import re
from encode import encode

here = Path(__file__).resolve().parent
modules = """Cubics Data Field Finite Reduction Aggregation Powers Primal Moments
Slices Simplex Uniqueness Mixture Parameters Segments Middle Support Prices Lower Dual Cover Costs Optimum Square Full
Problem Window Tickets Rounding GridSites Sampling GridLower PriceSums SampleCover GridUpper Packing Separation Checkerboard Dictionary Prellberg Curvature Midpoints FiniteRate Conic Integral
Board22 Board23 Bias Sector Volume NormIdentity NormBound Denominator Lattice Bands Quantized Exceptional Cash CashLift LineBill Bills BillBound IntegerGap
LinePrices PointTable Board40 Value40 MoreBoards FourSets FourTables
CircleCost CircleSum Defect Slot TwoDistances Transition SlotSum MovingP MovingQ DerivativeBill
CircularCut Enclosure Forced TwoJumps Later Early Syndetic
Matching DoubleMap Doubled RectangleGap AxisCharge ResidueBox StripeCap SmallSides FourFive Ordinary Queens Exceptions AllQuotients Modulus""".split()


def build(wide, path, replay=True):
    source = here.parent / ('wide/wide.txt' if wide else 'exact/triangles.txt')
    data = encode(source)
    if not wide and (here/'Data.lean').read_bytes() != data:
        raise ValueError('Data.lean out of sync with triangles.txt')
    print('Input', source.name, flush=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(path)] + [
        str(Path(s).resolve()) for s in env.get('LEAN_PATH','').split(os.pathsep)
        if s and Path(s).resolve() != here])
    for name in modules:
        src = name+'.lean'
        if name == 'Data':
            (path/src).write_bytes(data)
        else:
            code = (here/src).read_text(encoding='utf8')
            if wide and name in ('Finite','Moments'):
                if code.count('atoms.length = 120') != 1:
                    raise ValueError('unexpected count declaration')
                code = code.replace('atoms.length = 120','atoms.length = 133')
            (path/src).write_bytes(code.encode('utf8'))
        print('Checking', name, flush=True)
        r = subprocess.run(['lean','-s','65536','-o',name+'.olean',src],
                           cwd=path,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                           encoding='utf8',errors='replace')
        if r.stdout:
            print(r.stdout, end='', flush=True)
        r.check_returncode()
        if 'sorryAx' in r.stdout or 'declaration uses' in r.stdout:
            raise ValueError('proof gap')
        audit = {'Doubled': ['Rectangle.doubled'],
                 'RectangleGap': ['Rectangle.rectangle_gap'],
                 'AxisCharge': ['Rectangle.two_axes'],
                 'Queens': ['Rectangle.Setup.queens','Rectangle.Queens.bound'],
                 'AllQuotients': ['Rectangle.Setup.estimate'],
                 'Modulus': ['Rectangle.modular_four','Rectangle.modular_gap','Rectangle.modular_excess'],
                 'Full': ['Board.square_optimum'], 'Checkerboard': ['Board.Grid.prellberg_one'],
                 'Prellberg': ['Prellberg.conjecture_one','Prellberg.uniform_bound'],
                 'FiniteRate': ['Prellberg.refined_upper'],
                 'Conic': ['Prellberg.Conic.no_three','Prellberg.Conic.count','Prellberg.Conic.monochrome'],
                 'Integral': ['Prellberg.integer_upper','Prellberg.infinitely_many_boards'],
                 'Board22': ['Prellberg.Board22.bounds'],
                 'Board23': ['Prellberg.Board23.odd_lower','Prellberg.Board23.bounds'],
                 'Denominator': ['Prellberg.denominator_bound'],
                 'BillBound': ['Prellberg.gap_numerical'],
                 'IntegerGap': ['Prellberg.gap_four','Prellberg.integer_gap','Prellberg.five'],
                 'Board40': ['Prellberg.Board40.four','Prellberg.Board40.bound'],
                 'Value40': ['Prellberg.Board40.value','Prellberg.Board40.strict_floor'],
                 'MoreBoards': ['Prellberg.More.lower24even','Prellberg.More.lower25odd','Prellberg.More.lower28even'],
                 'FourTables': ['Prellberg.Four.exact22even','Prellberg.Four.exact23even','Prellberg.Four.exact23odd','Prellberg.Four.exact28even','Prellberg.Four.exact33odd','Prellberg.Four.exact40even'],
                 'CircularCut': ['Prellberg.periodic_cut'],
                 'Syndetic': ['Prellberg.bounded_gaps_four','Prellberg.bounded_gaps','Prellberg.board1907']}
        for theorem in audit.get(name, []):
            ax = re.search("'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^]]*)\]",r.stdout)
            if not ax or set(map(str.strip,ax[1].split(','))) != {'propext','Classical.choice','Quot.sound'}:
                raise ValueError('unexpected axiom report')
    print('PASS',source.name,'Prellberg Conjecture 1, integer gap, denominator, bounded gaps and board bounds, rectangle and modular gaps',flush=True)
    if replay:
        print('Checking proof terms against the library environment',flush=True)
        (path/'KernelReview.lean').write_bytes((here/'KernelReview.lean').read_bytes())
        r = subprocess.run(['lean','-s','65536','--run','KernelReview.lean',*modules],
                           cwd=path,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                           encoding='utf8',errors='replace')
        print(r.stdout,end='',flush=True)
        r.check_returncode()
        if 'PASS kernel replay' not in r.stdout:
            raise ValueError('kernel replay did not finish')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--wide',action='store_true',help='substitute the 133-triangle data')
    parser.add_argument('--skip-replay',action='store_true',help='omit the second kernel pass')
    args = parser.parse_args()
    print(subprocess.check_output(['lean','--version'],text=True).strip(),flush=True)
    with TemporaryDirectory(prefix='checker-',dir=here) as folder:
        build(args.wide,Path(folder),not args.skip_replay)
