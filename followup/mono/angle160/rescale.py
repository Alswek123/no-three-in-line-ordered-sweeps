"""Exact rescaling and a second computation of short line capacities."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd

import verify160 as ver
from line160 import read, require
from sectors import digest, table, parts

G = Q(73478515264,51957118025)
C = Q(1148101801,10**9)
PI = Q(314159265358,10**11)
EPS = Q(1,10**11)

# D, N, total visits, leaves, remaining parents, largest accepted score
stages = [
    (16,2048,6553600,5360643,1192957,6737639973196081),
    (32,4096,4771828,4377186,394642,13475279955762834),
    (64,8192,1578568,1516757,61811,26950559920549541),
    (128,16384,247244,247072,172,53901105602027948),
    (256,32768,688,688,0,107734827142509581)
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
    for b in range(1,8):
        peak = Q()
        for a in range(-b,b+1):
            if gcd(a,b) != 1:
                continue
            step = b if (a+b)%2 == 0 else 2*b
            value = length_sums(h, b, a)/step
            peak = max(value,peak)
        res.append(peak)
    res.append(Q(max(map(max,h)),8*10**5))
    return res


def audit(folder):
    ver.bounds()
    k,h,_ = read(table)
    require(k == 160 and sha256(table.read_bytes().replace(b'\r\n',b'\n')).hexdigest() == digest,
            "unexpected data")
    A = sum(map(sum,h))
    B = k*k*10**5
    require(A == 4156569442 and G*A/(2*B) == C, "mass")
    require(0 < EPS < Q(1,4) and PI < 16*ver.atan(5,10)-4*ver.atan(239,5), "pi")
    loads = direct(h)
    line = max(loads)
    require(line == Q(5653451,4000000), "load")
    require(G*line <= 2-3*EPS, "epsilon")
    print("Densities",A,B,max(map(max,h)))
    for i,v in enumerate(loads,1):
        print("height",i if i<8 else ">=8","before scaling",v,"after",v*G)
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
    require(largest == Q(26950559920549541,8192000000000000), "angular ratio")
    risk = Q(3,2)*largest*(G/PI)**2
    require(0 < risk <= 1-3*EPS, "pair bound")
    print("Angular ratio",largest)
    print("Risk bound",risk)
    print("Risk slack",1-risk)
    print("PASS rescaled arithmetic and cell-intersection check")
    print("This check uses the transcripts. Run verify160.py --exe to redo the angular cover.")


if __name__ == '__main__':
    audit(ver.BASE / "records")
