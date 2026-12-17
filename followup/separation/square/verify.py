"""Exact checks of the r22 input and records. Optionally rerun the angular solver."""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from lines import check, require
from sectors import run, parts, d0, n0, digest, table

BASE = Path(__file__).resolve().parent
PI_LO = Q(3141592,10**6)
COEFFICIENT = Q(2)
LIMIT = 32768
RE = re.compile(r'accepted (\d+) max (\d+) digest (\d+) remaining (\d+)(?: worst (\d+) at (\d+) (\d+) ([01]))?')


def atan(k, terms):
    return sum(Q((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(terms))


def bounds():
    require(PI_LO < 16*atan(5,6)-4*atan(239,3),'Machin lower bound')
    require(3/PI_LO**2 < Q(303964,10**6),'pi factor')
    require((1<<61)*303964*100 > 199*LIMIT*10**18,'rejection marker')
    require(parts==22 and d0==8 and n0==1024,'unexpected run parameters')


def one(folder, part, k, A, B):
    lines=(folder/f'sector{part:02d}.txt').read_text(encoding='ascii').splitlines()
    require(lines[:2]==[f'part {part} of {parts}',f'mass {A}/{B}'],'part and mass')
    d,n=d0,n0
    first=sum(2*y+1 for y in range(k*d) if (y//d)%parts==part)
    require(first==sum((2*r+1)*d*d for r in range(part,k,parts)),'sector rule')
    count=first
    visits=leaves=0
    largest=Q()
    stages=lines[2:-1]
    require(stages and len(stages)%2==0,'missing stages')
    for header,out in zip(stages[::2],stages[1::2]):
        require(count>0 and d<=8192 and header==f'D {d} N {n} count {count}','stage header')
        match=RE.fullmatch(out)
        require(match,'record syntax')
        good,value,tag,left,worst,x,y,u=map(int,match.groups('0'))
        require(count==good+left and value*303964*100<199*n*10**18 and tag<2**64,'totals')
        require((good>0 or value==0) and bool(left)==bool(match[5]),'missing field')
        if left:
            require(worst*303964*100>=199*n*10**18 and x<=y<k*d and (x<y or u==1),
                    'location or failure threshold')
            require((y//d)%parts==part,'outside sector')
        largest=max(largest,Q(value,n*10**12))
        visits+=count
        leaves+=good
        d,n,count=d*2,min(2*n,LIMIT),4*left
    require(count==0 and lines[-1]==f'PASS triangles {visits} leaves {leaves}','incomplete cover')
    require(4*leaves==3*visits+first,'subdivision tree')
    return first,visits,leaves,largest,lines


def verify(folder, exe=None, threads=8, other=None):
    bounds()
    k,A,B,mass,capacity,key=check(table)
    require(k==22 and key==digest and mass==COEFFICIENT,'wrong table')
    require(mass==2 and capacity==2,'mass or capacity')
    require(1<=threads<=64,'thread count')
    counts=[0,0,0]
    largest=Q()
    with TemporaryDirectory(prefix='angular-') as tmp:
        for j in reversed(range(parts)):
            first,visits,leaves,value,record=one(folder,j,k,A,B)
            if exe:
                run(exe,threads,tmp,j,j)
                require(one(Path(tmp),j,k,A,B)[4]==record,'replay differed')
            if other:
                require(one(other,j,k,A,B)[4]==record,'second record differed')
            print('part',j,'first',first,'visits',visits,'leaves',leaves,'max',value)
            largest=max(largest,value)
            counts=[u+v for u,v in zip(counts,(first,visits,leaves))]
    roots,total,accepted=counts
    require(roots==(k*d0)**2 and 4*accepted==3*total+roots,'global cover')
    kernel=3*largest/PI_LO**2
    risk=kernel*Q(201,400)
    require(0<risk<Q(39999,40000) and kernel<Q(199,100),'risk')
    require(Q(199,100)*Q(201,400)==Q(39999,40000),'strict allowance')
    print('roots',roots,'triangles',total,'leaves',accepted)
    print('largest angular ratio',largest)
    print('K <',kernel,float(kernel))
    print('R coefficient <',risk,float(risk))
    print('PASS full transcript arithmetic and line bound, mass',mass)
    if exe:
        print('PASS all angular records recomputed with supplied executable')
    if other:
        print('PASS equality with second record set')
    if not exe:
        print('No fresh angular recomputation in this command.')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--folder',type=Path,default=BASE/'records')
    parser.add_argument('--exe',type=Path)
    parser.add_argument('--threads',type=int,default=8)
    parser.add_argument('--other',type=Path)
    args=parser.parse_args()
    verify(args.folder,args.exe,args.threads,args.other)
