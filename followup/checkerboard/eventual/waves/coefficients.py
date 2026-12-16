"""Optional regeneration of price tables. Run from the folder containing this file.
The early rows are transcribed from the archived JSON witnesses. In a standalone
copy without that directory, leave early.txt intact. No third-party packages.
"""
from calc import solve
from math import lcm
from pathlib import Path
import json

def create():
    lines=[]
    data=Path('../../boards/fractional')
    small=[]
    for n in range(2,1001):
        for e in range(1+n%2):
            if n<36:
                if data.is_dir():
                    obj=json.loads((data/f'{n}-{e}.json').read_text())
                    keys=['n','e','fourDen','fourPrices']
                    small.append(json.dumps({key:obj[key] for key in keys},separators=(',',':')))
                continue
            value,x,_,_=solve(n,e)
            d=lcm(*(v.denominator for v in x))
            lines.append(' '.join(map(str,[n,e]+[int(v*d) for v in x])))
    Path('coefficients.txt').write_bytes(('\n'.join(lines)+'\n').encode())
    if small:
        Path('early.txt').write_bytes(('\n'.join(small)+'\n').encode())
    from peaks import write_large
    write_large(Path('late.txt'))

if __name__=='__main__':
    create()
