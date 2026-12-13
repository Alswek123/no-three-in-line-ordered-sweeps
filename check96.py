"""Read and validate the 96x96 transcript. With an executable, repeat the cover."""
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import re
import subprocess
import sys

import capacity
from margin import arctan_inv

root=Path(__file__).resolve().parent
table=root/'v96.dat'
record=root/'angular96.txt'
expected_hash='ef71152a939fad489ba86d605464966d45562c4fd32259003a35aa72ca5f962f'

def require(ok,label):
    if not ok: raise ValueError(label)

def replay(exe,threads,expected):
    require(1<=threads<=64,'thread count')
    cmd=[str(Path(exe).resolve()),str(table),str(threads),'16','2560','8192']
    got=[]
    with subprocess.Popen(cmd,text=True,stdout=subprocess.PIPE) as p:
        for line in p.stdout:
            print(line.strip(),flush=True)
            got.append(line.strip().split(' elapsed ')[0])
        require(p.wait()==0,'checker returned an error')
    require(got==expected,'recomputed transcript differs')
    print('PASS full cover reproduced, including all per-level digests')

def check():
    data=table.read_bytes().replace(b'\r\n',b'\n')
    require(hashlib.sha256(data).hexdigest()==expected_hash,'unexpected table')
    m,cap=capacity.check(table)
    require(m==Q(1445069063,921600000)>Q(196,125),'mass')
    require(cap==Q(2398399,1200000)<2,'line capacity')
    lines=record.read_text().splitlines()
    require(lines[0]=='mass 1445069063/921600000','header')
    D,N=16,2560
    n=(96*D)**2
    visits=leaves=0
    largest=Q(0)
    rows=lines[1:-1]
    require(rows and len(rows)%2==0,'incomplete transcript')
    for i in range(0,len(rows),2):
        require(n>0 and D<=8192 and rows[i]==f'D {D} N {N} count {n}','stage header')
        match=re.fullmatch(r'accepted (\d+) max (\d+) digest (\d+) remaining (\d+)(?: worst (\d+) at (\d+) (\d+) ([01]))?',rows[i+1])
        require(match,'malformed scores')
        good,v,digest,left,worst,x,y,u=map(int,match.groups('0'))
        require(n==good+left and v*303964<N*10**18 and digest<2**64,'stage totals')
        require(bool(left)==bool(match[5]),'missing or unexpected worst score')
        if left:
            require(worst*303964>=N*10**18 and x<=y<96*D and (x<y or u==1),'rejection')
        largest=max(largest,Q(v,N*10**12))
        visits+=n
        leaves+=good
        D,N,n=2*D,min(2*N,16384),4*left
    require(n==0 and lines[-1]==f'PASS triangles {visits} leaves {leaves}','incomplete cover')
    require(4*leaves==3*visits+(16*96)**2,'tree identity')
    pi_lo=Q(3141592,10**6)
    require(pi_lo<16*arctan_inv(5,6)-4*arctan_inv(239,3),'Machin bound')
    kernel=3*largest/pi_lo**2
    require(kernel<1,'angular margin')
    print('triangles',visits,'leaves',leaves)
    print('recorded K <',kernel)
    factor=Q(2000001,2000000)
    require(kernel*factor**2<Q(99999994,10**8),'scaled kernel')
    require(cap*factor<2 and m*factor>Q(1568001,10**6),'scaled mass or line capacity')
    print('scaled mass',m*factor)
    print('scaled line load <=',cap*factor)
    print('scaled kernel <',kernel*factor**2)
    print('PASS arithmetic for the stored record')
    return lines

if __name__=='__main__':
    if len(sys.argv) not in (1,3):raise SystemExit('usage: python check96.py [path_to_executable workers]')
    entries=check()
    if len(sys.argv)==3:
        replay(sys.argv[1],int(sys.argv[2]),entries)
    else:
        print('No angular replay requested.')
