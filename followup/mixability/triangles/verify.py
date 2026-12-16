"""Run the checks described in Triangles.pdf."""
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for name in ('triangles.py', 'minimum.py', 'octagon.py', 'example.py'):
        args = ['--test'] if name == 'example.py' else []
        print('Checking', name, *args, flush=True)
        subprocess.run([sys.executable, '-B', '-S', name, *args], cwd=here, check=True)
