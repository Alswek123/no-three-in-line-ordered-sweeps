"""Check a parity-sweep record or recompute every score from its integer table."""
from fractions import Fraction as Q
from pathlib import Path
import re
import subprocess
import argparse

from lines import check,require,D
from margin import arctan_inv

here = Path(__file__).resolve().parent
# Table hash, initial pivot subdivision, slope bins, stated strict corollary.
cases = {
    "m108": ("c74515d3a34e1beb44c49800add5433fcdc2e9672b2f761cd6267dbf58ce6ae6",16,3072,Q(1147,1000)),
    "m72": ("039cfd8c0427c59a9d235f6aa6f732dcee02793948d079b8f347618d2096b53e",16,2560,Q(1146,1000)),
    "m44": ("470cc903f44f89e008b45d3d61636acaad4718e4c9ac236e60e45637f1ef8880",8,1280,Q(114,100)),
}


def replay(exe,threads,table,d0,n0,expected):
    require(1 <= threads <= 64, 'thread count')
    cmd = [str(Path(exe).resolve()),str(table),str(threads),str(d0),str(n0),'8192']
    got = []
    with subprocess.Popen(cmd,text=True,stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            print(line.strip(),flush=True)
            got.append(line.strip().split(' elapsed ')[0])
        require(proc.wait()==0,'angular checker did not finish')
    require(got==expected,'scores or per-level digests differ')
    print('PASS full angular cover reproduced')


def verify(name,exe=None,threads=8):
    expected,d0,n0,goal = cases[name]
    table = here/(name+'.dat')
    k,A,B,mass,capacity,digest = check(table)
    require(digest==expected,'wrong table')
    require(mass>goal and capacity<2,'mass or capacity')
    record(table, k, A, B, d0, n0, D**2/2, exe, threads)
    print('PASS monochrome mass >', goal)


def record(table, k, A, B, d0, n0, factor, exe=None, threads=8):
    """Check the common angular calculation, then apply the lattice factor."""
    lines = table.with_suffix('.txt').read_text().splitlines()
    require(lines[0]==f'mass {A}/{B}','header')
    d,n = d0,n0
    count = (k*d)**2
    visits = leaves = 0
    largest = Q()
    stages = lines[1:-1]
    require(stages and len(stages)%2==0,'missing stages')
    for header,out in zip(stages[::2],stages[1::2]):
        require(count>0 and d<=8192 and header==f'D {d} N {n} count {count}','stage header')
        match = re.fullmatch(r'accepted (\d+) max (\d+) digest (\d+) remaining (\d+)(?: worst (\d+) at (\d+) (\d+) ([01]))?',out)
        require(match,'record syntax')
        good,value,tag,left,worst,x,y,u = map(int,match.groups('0'))
        require(count==good+left and value*303964<n*10**18 and tag<2**64,'totals')
        require((good>0 or value==0) and bool(left)==bool(match[5]),'missing field')
        if left:
            require(worst*303964>=n*10**18 and x<=y<k*d and (x<y or u==1),'unresolved location')
        largest = max(largest,Q(value,n*10**12))
        visits += count
        leaves += good
        d,n,count = d*2,min(2*n,16384),4*left
    require(count==0 and lines[-1]==f'PASS triangles {visits} leaves {leaves}','incomplete cover')
    require(4*leaves==3*visits+(k*d0)**2,'subdivision tree')
    pi_lo = Q(3141592,10**6)
    require(pi_lo<16*arctan_inv(5,6)-4*arctan_inv(239,3),'Machin bound')
    kernel = 3*largest/pi_lo**2
    risk = kernel*factor
    require(0<risk<=kernel<1,'risk')
    print('visits',visits,'leaves',leaves)
    print('K <',kernel,'R coefficient <',risk)
    print('PASS arithmetic for the stored record',flush=True)
    if exe:
        replay(exe,threads,table,d0,n0,lines)
    else:
        print('No angular replay requested.')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('case',choices=cases)
    p.add_argument('--exe',help='compiled fast.cpp')
    p.add_argument('--threads',type=int,default=8)
    args = p.parse_args()
    verify(args.case,args.exe,args.threads)
