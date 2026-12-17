"""The parity split on 175 orbits. Exact checks of additional capacities."""
from pathlib import Path
import sys
from hashlib import sha256
BASE = Path(__file__).resolve().parent
sys.path.insert(0, str((BASE/'../../checkerboard/wide').resolve()))
from solid import (Q, box, pieces, expand, upper, require, profiles, peak, gcd, alpha)

def coefficients(path):
    vals=list(map(int,Path(path).read_text('ascii').split()))
    require(len(vals)==175 and max(map(abs, vals))<=30000,'wrong weights')
    return vals

def expand_first(vals):
    out=[]
    for (tri,mass),v in zip(pieces(),vals,strict=True):
        for flip in (False,True):
            for i in (-1,1):
                for j in (-1,1):
                    pairs=[((x+y-1)*i/2,(x-y-1)*j/2) for x,y in tri]
                    terms=tuple(z[::-1] if flip else z for z in pairs)
                    out.append((terms,mass*(50000+i*j*v)/200000))
    require(len(out)==1400 and sum(w for t,w in out)*2==alpha,'mass')
    return out

def check(path,maxh=11):
    vals=coefficients(path)
    raw=list(expand())
    g=expand_first(vals)
    require(all(t==u and 5*w<=4*v for (t,w),(u,v) in zip(g,raw,strict=True)),'comparison')
    print('Input',sha256(Path(path).read_bytes().replace(b'\r\n',b'\n')).hexdigest(),flush=True)
    print('PASS 1400 terms, mass alpha/2, multiplier at most 4/5',flush=True)
    for x,y in [(1,0),(0,1),(2,1),(2,-1)]:
        value,n=peak(profiles(g,x,y))
        print(x,y,n,upper(value),flush=True)
        require(value<=1,'capacity')
    for a in range(3,maxh+1):
        for b in range(1,a):
            if (a+b)%2==0 or gcd(a,b)!=1:
                continue
            value,n=peak(profiles(raw,a,b))
            print(a,b,n,upper(4*value/5),flush=True)
            require(4*value/5<1,'extra line')
    print('PASS capacity checks through',maxh,flush=True)
if __name__=="__main__":
    check(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 11)
