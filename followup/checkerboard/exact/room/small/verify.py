"""Standard-library exact checks. Run without -O."""
from pathlib import Path
from basis31 import (K, geometry, system, alternative, indispensable, basis_case,
                     all_case)
from minima import sharp
import jumps

if not __debug__:
    raise RuntimeError("assertions required")

here = Path(__file__).resolve().parent


def main():
    table,_ = geometry()
    A = system(table)
    indispensable(table,A)
    alternative(table,A)
    table,A,basis,R,_,w = basis_case()
    all_case(A,basis,R)
    cert = '\n'.join(' '.join(str(t) for z in (w[j],*sum(table[j][1],()))
                    for t in z.parts()) for j in basis)
    assert cert == (here/'lean/triangles31.txt').read_text(encoding='ascii').strip()
    optima = sharp(table,A)
    lines = (here/'bounds17.txt').read_text(encoding='ascii').splitlines()
    assert optima == [K(*map(int,s.split()[1:])) for s in lines]
    print('PASS 17 exact lower bounds and matching constructions')
    jumps.run()
    print('PASS all checks, including agreement on every exact minimum')


if __name__=='__main__':
    main()
