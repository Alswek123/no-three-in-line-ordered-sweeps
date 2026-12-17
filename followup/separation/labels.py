"""Inspect directions and reduced gap ratios of small integer point sets.
Use one x y pair per line. The report concerns the label conditions,
not the auxiliary height bounds used to prove existence asymptotically.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path

def triple(a,b,c):
    x,y=b[0]-a[0],b[1]-a[1]
    X,Y=c[0]-b[0],c[1]-b[1]
    if x*Y!=X*y:
        return
    r=gcd(x,y)
    s=gcd(X,Y)
    return (x//r,y//r),Fraction(min(r,s),max(r,s))

def audit(points):
    u=sorted(points)
    if any(len(p)!=2 or any(type(x)!=int for x in p) for p in u):
        raise ValueError("expected pairs of integers")
    if len(set(u))!=len(u):
        raise ValueError("duplicate point")
    lines=Counter()
    dirs=Counter()
    ratios=Counter()
    incidence=[]
    for sites in combinations(u,3):
        labels=triple(*sites)
        if labels is None:
            continue
        d,r=labels
        x,y=sites[0]
        lines[d,d[0]*y-d[1]*x]+=1
        dirs[d]+=1
        ratios[r]+=1
        incidence.append((sites,d,r))
    four=all(a==1 for a in lines.values())
    basic=all(max(map(abs,d))>1 for d in dirs)
    star=all(dirs[d]==1 or ratios[r]==1 for _,d,r in incidence)
    return dict(points=len(u),triples=len(incidence),four_free=four,
                basic=basic,monochromatic=len({(x+y)%2 for x,y in u})<=1,
                all_directions_unique=len(dirs)==len(incidence),
                all_ratios_unique=len(ratios)==len(incidence),
                every_triple_has_a_unique_label=star),incidence

def test():
    A=[(0,0),(3,1),(12,4)]
    B=[(0,2),(3,3),(9,5)]
    C=[(4,0),(7,9),(8,12)]
    # A and B are parallel with different ratios. A and C have equal ratios.
    for s in (A+B,A+C,A+B+C):
        print(audit(s))
    ab,ac,abc=(audit(s)[0] for s in (A+B,A+C,A+B+C))
    if not (ab['triples']==ac['triples']==2 and abc['triples']==3 and
            not ab['all_directions_unique'] and ab['all_ratios_unique'] and
            ac['all_directions_unique'] and not ac['all_ratios_unique'] and
            ab['every_triple_has_a_unique_label'] and ac['every_triple_has_a_unique_label'] and
            not abc['every_triple_has_a_unique_label'] and abc['basic'] and abc['four_free'] and abc['monochromatic']):
        raise ValueError("small examples")
    if audit([(0,j) for j in range(4)])[0]['four_free']:
        raise ValueError("four on a column")
    if triple((0,0),(0,9),(0,15))!=((0,1),Fraction(2,3)):
        raise ValueError("vertical ratio")
    print("PASS example with two different witnesses")

if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("file",type=Path,nargs="?")
    args=parser.parse_args()
    if args.file is None:
        test()
    else:
        rows=[tuple(map(int,row.split())) for row in args.file.read_text("utf8").splitlines() if row.strip()]
        data,entries=audit(rows)
        for key,value in data.items():
            print(key,value)
        for s,d,r in entries:
            print(s,"direction",d,"ratio",r)
