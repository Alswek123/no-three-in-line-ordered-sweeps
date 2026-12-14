"""Build the exact prefix tables and optionally redo the angular cover.

Run solid.py as well to verify the full line capacities. The command without
--exe checks the input hashes, tree counts and final bounds, not the maxima.
"""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'checkerboard'/'wide'))
sys.path.insert(0, str(here.parents[1]))
from solid import K, Q, box, ceil, pieces, setup, require, alpha
from margin import arctan_inv

cuts = (500,497,494,488,482,476,473,470,467,464,458,450,445,440,430,421,412,405,397,0)
scale = 10**11
N = 4800
P = 2**20


def bases():
    counts = [0,0,0]
    for tri,wt in pieces():
        # D4 orbit represented by x >= |y|, x the radius.
        v = [((1-a+b)/2,(1-a-b)/2,K(int(i==0))) for i,(a,b) in enumerate(tri)]
        require(all(x>=y and x>=-y and 2*x<=1 for x,y,z in v),'octant')
        pts = [(1000*x,1000*y) for x,y,z in v]
        outer = all(y>=0 and x-y<=331 and 457<=x+y<=789 and 228<=x<=500
                    for x,y in pts)
        if outer and all(x<=379 for x,y in pts):
            counts[0] += 1
        elif outer and all(x>=410 for x,y in pts):
            counts[1] += 1
        else:
            require(all(378<=x<=411 and -64<=y<=64 for x,y in pts),'support test')
            counts[2] += 1
        yield v,wt
    require(counts==[57,76,42],'support counts')


def clip(v,radius):
    # Carry the marked barycentric coordinate in the last component.
    polygon = []
    for s,t in zip(v,v[1:]+v[:1]):
        a,b = s[0]-radius,t[0]-radius
        if a<=0:
            polygon.append(s)
        if (a<0 and b>0) or (a>0 and b<0):
            ratio = a/(a-b)
            polygon.append(tuple(u+ratio*(z-u) for u,z in zip(s,t)))
    require(len(polygon)<=4,'clipped triangle')
    for x,y,z in polygon:
        require(x<=radius and 0<=z<=1,'interpolation')
    return polygon


def area(v):
    (x,y,_),(a,b,_),(c,d,_) = v
    return (a-x)*(d-y)-(c-x)*(b-y)


def split(original,weight,radius):
    polygon = clip(original,radius)
    total = K()
    for i in range(1,len(polygon)-1):
        tri = [polygon[0],polygon[i],polygon[i+1]]
        ratio = area(tri)/area(original)
        require(ratio>=0,'orientation')
        if ratio==0:
            continue
        for j in range(3):
            if tri[j][2]>0:
                mass = weight*ratio*tri[j][2]
                total += mass
                yield tri[j:]+tri[:j],mass
    require(total<=weight and (radius<K(1)/2 or total==weight),'conservation')


def table(originals,hi):
    radius = K(hi)/1000
    for v,wt in originals:
        for tri,mass in split(v,wt,radius):
            for i in [-1,1]:
                for j in [-1,1]:
                    yield [(i*x,j*y) for x,y,z in tri],mass/2
                    yield [(j*y,i*x) for x,y,z in tri],mass/2


def encode(rows):
    lines = []
    total = K()
    for tri,wt in rows:
        total += wt
        row = [ceil(box(3*wt)[1]*scale,Q)]
        for pt in tri:
            for u in pt:
                a,b = box(u)
                row += [a*scale//Q,ceil(b*scale,Q)]
        lines.append(' '.join(map(str,row)))
    data = (f'{scale} {len(lines)}\n'+'\n'.join(lines)+'\n').encode()
    return data,total,len(lines)


def check(rows,lo,hi,k):
    require(rows[0]==f'layer {lo} {hi} atoms {k} bins {N} {N}','header')
    require(rows[-1]=='PASS','end marker')
    d,count = 32,136
    visits = leaves = full = part = 0
    for s in rows[1:-1]:
        size,c,left,a,b,tag = map(int,s.split())
        require(size==d and 0<count==c and d<=16384 and 0<=left<=c,'tree counts')
        require(0<=b<=a and (c>left or a==0) and 0<=tag<2**64,'score field')
        visits += c
        leaves += c-left
        full,part = max(full,a),max(part,b)
        d,count = 2*d,4*left
    require(count==0 and 4*leaves==3*visits+136,'tree coverage')
    require(608*full<7000*N*P**2 and 608*part<3000*N*P**2,'angular bounds')
    return visits,leaves,full,part


def run(exe,threads):
    require(1<=threads<=64,'workers')
    pi_lo = Fraction(3141592,10**6)
    require(pi_lo<16*arctan_inv(5,6)-4*arctan_inv(239,3),'Machin')
    require(6/pi_lo**2<Fraction(608,1000),'prefactor')
    require(cuts[0]==500 and cuts[-1]==0 and all(x>y for x,y in zip(cuts,cuts[1:])),'partition')
    setup()
    base = list(bases())
    records = iter((here/'cover.txt').read_text().splitlines())
    visits = leaves = full = part = 0
    last = alpha
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'prefix.dat'
        for hi,lo in zip(cuts,cuts[1:]):
            data,mass,k = encode(table(base,hi))
            require(0<mass<=last and (hi<500 or mass==alpha),'nested mass')
            last = mass
            require(next(records)==sha256(data).hexdigest(),'table hash')
            lines = []
            for s in records:
                lines.append(s)
                if s=='PASS':
                    break
            v,l,a,b = check(lines,lo,hi,k)
            visits += v
            leaves += l
            full,part = max(full,a),max(part,b)
            if exe:
                path.write_bytes(data)
                command = [str(Path(exe).resolve()),str(path),str(threads),str(lo),str(hi)]
                output = subprocess.check_output(command,text=True).splitlines()
                require(output==lines,'replay or digest mismatch')
                print('replayed',lo,hi,k,flush=True)
    require(next(records,None) is None,'extra lines')
    factor = Fraction(608,1000*N*P**2)
    print('visits',visits,'leaves',leaves)
    print('full <',factor*full,'part <',factor*part)
    print('PASS all prefix hashes and stored bounds')
    print('PASS full angular replay' if exe else 'No angular replay requested.')


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--exe',help='compiled radon.cpp')
    parser.add_argument('--threads',type=int,default=8)
    args = parser.parse_args()
    run(args.exe,args.threads)
