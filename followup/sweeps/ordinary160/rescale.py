"""Exact rescaling and a second computation of short line capacities."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd

import verify160 as ver
from line160 import read, require
from sectors import digest, table, parts

C = Q(1568603294,10**9)
G = C / Q(1003905367,640000000)
PI = Q(314159265358,10**11)
EPS = Q(1,10**11)

# D, N, total visits, leaves, remaining parents, largest accepted score
stages = [
    (20,2240,10240000,9307077,932923,7369293730396000),
    (40,4480,3731692,3600203,131489,14738587417906788),
    (80,8960,525956,518238,7718,29477174812883312),
    (160,17920,30872,28881,1991,58954217343293592),
    (320,32768,7964,7851,113,107802103971786393),
    (640,32768,452,452,0,107735118554965841)
]


def length_sums(h, b, a):
    # For by=ax+c, intersect each cell with the strip's central line
    # for all integer intercepts in that cell. Length in units 1/|a|.
    k = len(h)
    if not a:
        return Q(max(map(sum,zip(*h))), k*10**5)
    step = abs(a)
    weights = defaultdict(int)
    for i, row in enumerate(h):
        for j, height in enumerate(row):
            if height == 0:
                continue
            c0 = b*j - a*i
            for c in range(c0-max(0,a)+1, c0+b-min(0,a)):
                lo = c0-c if a>0 else c-c0-b
                length = min(step,lo+b)-max(0,lo)
                if length>0:
                    weights[c] += height*length
    return Q(max(weights.values()),k*step*10**5)


def direct(h):
    res = []
    for b in range(1,5):
        peak = Q()
        for a in range(-b,b+1):
            if gcd(a,b) != 1:
                continue
            step = b
            value = length_sums(h, b, a)/step
            peak = max(value,peak)
        res.append(peak)
    res.append(Q(max(map(max,h)),5*10**5))
    return res


def audit(folder):
    ver.bounds()
    k,h,_ = read(table)
    require(k == 160 and sha256(table.read_bytes().replace(b'\r\n',b'\n')).hexdigest() == digest,
            "unexpected data")
    A = sum(map(sum,h))
    B = k*k*10**5
    require(A == 4015621468 and G*A/B == C, "mass")
    require(0 < EPS < Q(1,4) and PI < 16*ver.atan(5,10)-4*ver.atan(239,5), "pi")
    loads = direct(h)
    line = max(loads)
    require(line == Q(31984683,16000000), "load")
    require(G*line <= 2-3*EPS, "epsilon")
    print("Densities",A,B,max(map(max,h)))
    for i,v in enumerate(loads,1):
        print("height",i if i<5 else ">=5","before scaling",v,"after",v*G)
    print("Scale",G,"mass",C,"line limit",line*G)
    totals = defaultdict(lambda: [0,0,0,0])
    largest = Q()
    for j in range(parts):
        _,_,_,best,rows = ver.one(folder,j,k,A,B)
        largest = max(largest,best)
        for head,body in zip(rows[2::2],rows[3::2]):
            d,n,count = map(int, head.split()[1:6:2])
            good,value,_,left,*_ = map(int,ver.RE.fullmatch(body).groups("0"))
            z = totals[d,n]
            z[0]+=count
            z[1]+=good
            z[2]+=left
            z[3]=max(z[3],value)
    summary = [(*key,*totals[key]) for key in sorted(totals)]
    require(summary == stages, "stage data")
    for row in summary:
        print("D N visits leaves remaining max",*row)
    require(largest == Q(1842323432599,560000000000), "angular ratio")
    risk = 3*largest*(G/PI)**2
    require(0 < risk <= 1-3*EPS, "pair bound")
    print("Angular ratio",largest)
    threshold=Q(10**6,303964)
    require(largest < threshold and 3*threshold*(G/PI)**2 <= 1-3*EPS, "common threshold")
    require(C - Q(115613761369791803,73728000000000000) > Q(49129,10**8), "comparison")
    print("Common risk slack",1-3*threshold*(G/PI)**2)
    print("Risk bound",risk)
    print("Risk slack",1-risk)
    print("PASS rescaled arithmetic and cell-intersection check")
    print("This check uses the transcripts. Run verify160.py --exe to redo the angular cover.")


if __name__ == '__main__':
    audit(ver.BASE / "records")
