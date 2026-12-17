"""Cross-check the line bounds by accumulating cell lengths at all breakpoints.
Check also the printed table of the angular cover. Standard library only.
"""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
from lines import read, require, max_chord, scale
from sectors import table
from verify import one, bounds, parts

BASE=Path(__file__).resolve().parent

def peak(h,b,a):
    k=len(h)
    if a==0:
        cols=[sum(row) for row in zip(*h)]
        require(len(set(cols))==1,"different column sums")
        return Q(cols[0],scale*k)
    d=abs(a)
    totals=defaultdict(int)
    for i,row in enumerate(h):
        for j,value in enumerate(row):
            l=b*j-a*i
            for c in range(l-d,l+d+b+1):
                left=l-c if a>0 else c-l-b
                length=max(0,min(d,left+b)-max(0,left))
                totals[c]+=length*value
    return Q(max(totals.values()),d*k*scale*b)

def header():
    bounds()
    k,h,t=read(table)
    limits={(1,-1):Q(2),(1,0):Q(2),(1,1):Q(3618311,2200000),
            (2,-1):Q(3177437,2200000),(2,1):Q(527999,440000)}
    for (b,a),v in limits.items():
        w=peak(h,b,a)
        require(w==v==max_chord(h,b,a)[0],"disagreement on capacity")
        print(b,a,w)
    require(max(map(max,h))==592000 and min(map(min,h))==0,'height range')
    require(max(map(max,t))==1138219 and min(map(min,t))==-119624,'time range')
    require(Q(592000,3*scale)==Q(148,75)<2,"tail")
    stats=defaultdict(lambda:[0,0,0,0])
    for j in range(parts):
        a=one(BASE/'records',j,k,96800000,48400000)[-1]
        for x,y in zip(a[2:-1:2],a[3:-1:2]):
            _,d,_,n,_,c=x.split()
            _,v,_,s,_,_,_,left,*_=y.split()
            cnt=stats[int(d),int(n)]
            cnt[0]+=int(c)
            cnt[1]+=int(v)
            cnt[2]+=int(left)
            cnt[3]=max(cnt[3],int(s))
    require(dict(stats)=={(8,1024):[30976,24853,6123,6703931475144859],
                          (16,2048):[24492,22499,1993,13407888661903624],
                          (32,4096):[7972,7836,136,26815194907668483],
                          (64,8192):[544,544,0,53412321411379197]},"table")
    q=max(Q(v[3],n*10**12) for (d,n),v in stats.items())
    require(q==Q(1675986082737953,256000000000000),"largest normalized score")
    require(3*q/Q(3141592,1000000)**2==Q(5027958248213859,2526617675382784),"constant")
    print("PASS chord cross-check and printed numerical bounds")
if __name__=="__main__":
    header()
