"""The sixteen polygons. Integer cell membership and tests for perfect filling.
Python 3.10+, standard library only. Run with --help for the different modes.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from functools import lru_cache
import argparse, json, sys


def check(ok,msg):
    if not ok:
        raise ValueError(msg)


def poly(t):
    return t**3+12*t*t+24*t-18


def values(t):
    alpha=(1584+504*t+68*t*t)/1203
    h=(342-438*t-40*t*t)/1203
    return h/alpha, 1/alpha


LO=Q(576092348505451847,10**18)
HI=LO+Q(1,10**18)
check(poly(LO)<0<poly(HI),'cubic isolator')
check(all(poly(i)%5 for i in range(5)),'irreducible mod 5')
check(504*(-40)-68*(-438)==9624,'independence')


def cuts(t):
    H,V=values(t)
    return H,V,H+V-Q(1,2),Q(1,2)-2*H,Q(1,2)+2*H,1-H,1+H,2*V


LIMITS=tuple((min(a,b),max(a,b)) for a,b in zip(cuts(LO),cuts(HI)))


def part(m,i,scale=1,offset=0):
    """Floor(m * cuts(root)[i] * scale + offset) with provable rounding."""
    lo,hi=LO,HI
    a,b=LIMITS[i]
    while True:
        left=m*scale*a+offset
        right=m*scale*b+offset
        x=left.numerator//left.denominator
        if x==right.numerator//right.denominator:
            return x
        mid=(lo+hi)/2
        if poly(mid)<0:lo=mid
        else:hi=mid
        a,b=sorted((cuts(lo)[i],cuts(hi)[i]))


@lru_cache(maxsize=32)
def levels(m):
    check(m>=1,'positive side')
    # Sites are tested in doubled integer indices. All cut levels
    # are irrational at positive m, so floor + 1 implements a lower bound.
    return (part(m,3)+1,part(m,4),part(m,2,2)+1,part(m,5),
            part(m,6)+1,part(m,7))


def group(m,i,j):
    if not 0<=i<m or not 0<=j<m:return ''
    a,b,G,F,E,W=levels(m)
    u,v=2*i+1-m,2*j+1-m
    s,r=sorted((abs(u),abs(v)))
    t,d=r+s,r-s
    if a<=s<=r<=b and F+1<=t<=E-1:
        return 'A'+('+' if u>0 else '-')+('+' if v>0 else '-')
    if r<b+1 or s>=a or not G<=d<=F:return ''
    arm=('R' if abs(u)>abs(v) else 'S')
    i,j=(u,v) if arm=='R' else (v,u)
    if t<=F:return 'B'+arm+('+' if i>0 else '-')
    if E<=t<=W:return 'C'+arm+('+' if i>0 else '-')+('+' if j>0 else '-')
    return ''


def cells(m):
    for i in range(m):
        for j in range(m):
            label=group(m,i,j)
            if label:yield i,j,label


def diagnosis(m):
    """First failed necessary test for total weight 2m. See Polygons.pdf."""
    check(m>0,"positive width")
    if m%2:return "odd-side obstruction"
    if m==2:return "possible"
    b=m//2
    a=part(m,3,Q(1,2),Q(1,2))
    e=2*part(m,0,Q(1,2))+1
    k=b-2*a
    w=2*a+e
    left,right=part(m,2)+1,part(m,1)
    check(a>=1 and k>=0 and w%2==1 and w>=3,"cut parameters")
    if k>2*e:return "central capacity"
    if right-left+1<w:return "outer capacity"
    delta=2*e-k
    check(delta in (0,1),"count alternatives")
    c=2*a*b-a*a+b*e
    d12=e*(12*b*b+e*e-1)+2*b*(4*b*b-1)-2*k*(3*b*b+k*k-1)
    spread=12*c*c+w*w*(w*w-1)-w*d12
    f=-w**3+11*w*w*e+5*w*e*e-3*e**3+4*w
    check(4*spread==2*a*f,"factorization")
    check(4*c==3*(w+e)**2-4*e**2-4*delta*w,"first moment")
    if spread>0:return "variance"
    check(right-left+1==w,"short interval")
    if 2*c!=w*(left+right):return "forced midpoint"
    if spread!=0:return "forced variance"
    raise ArithmeticError("unexpected equality")


def passes(m):
    return diagnosis(m)=="possible"


def check_points(m,P,all_directions=True):
    P=[tuple(p) for p in P]
    check(len(P)==len(set(P)) and all(type(x) is int for p in P for x in p),'integer set')
    check(all(group(m,i,j) for i,j in P),'cell outside the polygons')
    for f in (lambda x,y:x,lambda x,y:y,lambda x,y:x+y,lambda x,y:x-y):
        seen={}
        for p in P:
            t=f(*p)
            seen[t]=seen.get(t,0)+1
            check(seen[t]<=2,'four-direction capacity')
    bad=[]
    for (x,y),(a,b),(i,j) in combinations(P,3):
        if (a-x)*(j-y)==(b-y)*(i-x):
            bad.append(((x,y),(a,b),(i,j)))
            if all_directions:raise ValueError(('collinear',bad[0]))
    if len(P)==2*m:check(passes(m),'necessary conditions failed')
    print('PASS',m,'points',len(P),'missing',2*m-len(P),
          'collinear triples',len(bad),'type','all lines' if all_directions else 'four families')
    return bad


def scan(limit):
    from collections import Counter
    check(limit>=1,'positive scan limit')
    counts=Counter(diagnosis(m) for m in range(1,limit+1))
    check(counts['possible']==int(limit>=2),'unexpected perfect filling')
    print('through',limit,dict(counts))


def eighteen():
    P=json.loads(Path(__file__).with_name('eighteen.txt').read_text())
    check_points(18,P)
    S=list(cells(18))
    check(len(S)==76 and len(P)==28 and len(set(g for i,j,g in S))==16,'count')
    check(all(i in (4,13) or abs(i+j-17) in (5,7,11)
              or abs(i-j) in (5,7,11) for i,j,g in S),'line cover')
    check(len(set(group(18,i,j) for i,j in P))==16,'representation')
    print('PASS upper 28 from a cover of all 76 sites by 14 lines')
    return P


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--example',action='store_true')
    parser.add_argument('--scan',type=int)
    parser.add_argument('--width',type=int)
    parser.add_argument('--csv',action='store_true',help='emit allowed cells in CSV format')
    parser.add_argument('--check',type=Path,help='JSON list of points, tested in all directions')
    parser.add_argument('--four',type=Path,help='JSON list of points, require the four basic families only')
    args=parser.parse_args()
    if args.example:eighteen()
    if args.scan is not None:scan(args.scan)
    if args.width is not None:
        m=args.width
        check(m>=1,'positive width')
        if args.csv:
            print('i,j,polygon')
            for i,j,label in cells(m):print(i,j,label,sep=',')
        else:
            from collections import Counter
            counts=Counter(label for _,_,label in cells(m))
            print('width',m,'allowed',sum(counts.values()),'components',len(counts))
            print('full weight 2m',diagnosis(m))
        if args.check:check_points(m,json.loads(args.check.read_text()),True)
        if args.four:check_points(m,json.loads(args.four.read_text()),False)
    elif args.csv or args.check or args.four:
        parser.error('specify a width for site tests')


if __name__=='__main__':
    main()
