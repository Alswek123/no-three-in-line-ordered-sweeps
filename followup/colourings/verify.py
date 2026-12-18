"""Run the standard-library arithmetic and finite diagnostics, compare transcript."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent


def execute():
    run = subprocess.run([sys.executable, '-I', '-B', '-S', 'exact.py'], cwd=root,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    result = run.stdout.decode('ascii').replace('\r\n', '\n')
    if run.returncode or run.stderr or result != (root / 'results.txt').read_text('ascii'):
        sys.exit('Unexpected transcript\n' + result + run.stderr.decode('utf8','replace'))
    print(result, end='')


if __name__ == '__main__':
    execute()
