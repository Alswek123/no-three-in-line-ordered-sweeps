"""Check consistency of the stored counters and compute the homogeneous margin.

This reads the transcript. To regenerate its values use verify.py with the binary.
"""
from fractions import Fraction as Q
from pathlib import Path
import re
import capacity

def require(ok):
    if not ok:raise ValueError("inconsistent record or insufficient margin")

def arctan_inv(k,count):
    return sum(Q((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(count))

def check():
    root=Path(__file__).resolve().parent
    data=(root/"angular.txt").read_text().splitlines()
    require(data[0]=="mass 563760084/360000000")
    rows=data[1:-1]
    require(len(rows)%2==0)
    count=(60*16)**2
    D,N=16,2304
    ntri=nleaf=0
    maximum=Q(0)
    for i in range(0,len(rows),2):
        require(rows[i]==f"D {D} N {N} count {count}" and count>0)
        entry=re.fullmatch(r"accepted (\d+) max (\d+) digest (\d+) remaining (\d+)(?: worst (\d+) at \d+ \d+ [01])?",rows[i+1])
        require(entry)
        good,score,digest,left,worst=map(int,entry.groups("0"))
        require(good+left==count and score*303964<N*10**18)
        require((not left and not worst) or (left and worst*303964>=N*10**18))
        maximum=max(maximum,Q(score,N*10**12))
        ntri+=count
        nleaf+=good
        count=4*left
        D*=2
        N=min(16384,2*N)
    require(count==0 and data[-1]==f"PASS triangles {ntri} leaves {nleaf}")
    print("triangles, leaves", ntri,nleaf)
    # Machin's formula and alternating-series bounds.
    p=Q(3141592,10**6)
    require(p<16*arctan_inv(5,6)-4*arctan_inv(239,3))
    require(16*arctan_inv(5,7)-4*arctan_inv(239,2)<Q(355,113))
    mass,cap=capacity.check(root/"v60.dat")
    K=maximum*3/(p*p)
    f=Q(2000001,2000000)
    print("unscaled kernel <",K)
    print("scaled kernel <",K*f*f)
    print("scaled line cap <=",cap*f)
    print("scaled mass",mass*f)
    require(K*f*f<Q(99999992,10**8) and cap*f<2 and mass*f>Q(1566001,1000000))
    print("PASS transcript consistency and scaling")
if __name__=="__main__":check()
