"""Build the alternative segment proof in an isolated directory and replay it.
Run under Lean 4.19.0 and Mathlib v4.19.0. No Python packages are needed.
"""
import argparse
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
base = here.parents[1] / 'lean'
ours = set('LineTest LineData LineIntegral LineProjection LineMeasure Parameters LinePrices21 Lower'.split())
short = 'Cubics Field LineTest LineData LineIntegral LineProjection LineMeasure'.split()
complete = """Cubics Field LineTest LineData LineIntegral LineProjection LineMeasure Parameters Segments Middle LinePrices21 Lower
Problem Window Tickets Rounding GridSites Sampling Packing Separation
Dual Cover Costs Optimum Square Full GridLower PriceSums SampleCover GridUpper Checkerboard Dictionary Prellberg""".split()


def run(folder, modules):
    env = os.environ.copy()
    external = []
    for item in env.get('LEAN_PATH', '').split(os.pathsep):
        if item and Path(item).resolve() not in (here, base):
            external.append(str(Path(item).resolve()))
    env['LEAN_PATH'] = os.pathsep.join([str(folder)] + external)
    # Local modules take precedence. The replay checks the closed import list.
    def invoke(*args):
        result = subprocess.run(['lean', '-j', '2', '-s', '32768', *args],
            cwd=folder, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            encoding='utf8', errors='replace')
        print(result.stdout, end='', flush=True)
        result.check_returncode()
        if 'sorryAx' in result.stdout or 'declaration uses' in result.stdout:
            raise ValueError('unexpected proof dependency')
        return result.stdout
    for name in modules:
        src = name + '.lean'
        code = ((here if name in ours else base)/src).read_text(encoding='utf8')
        (folder/src).write_bytes(code.encode('utf8'))
        print('Checking', name, flush=True)
        invoke('-o', name+'.olean', src)
    audit = 'LineReview.lean'
    (folder/audit).write_bytes((here/audit).read_bytes())
    if 'PASS kernel replay' not in invoke('--run', audit, *modules):
        raise ValueError('incomplete replay')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--measure', action='store_true',
                        help='stop after the projection theorem and its replay')
    args = parser.parse_args()
    print(subprocess.check_output(['lean', '--version'], text=True).strip(), flush=True)
    with TemporaryDirectory(prefix='lines-') as folder:
        run(Path(folder), short if args.measure else complete)
