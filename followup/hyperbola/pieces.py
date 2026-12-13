"""Exact chamber decomposition for the four residue projections."""
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd,lcm
# coordinate order t,c,d
E=((0,0,0),(1,0,0),(0,1,0),(-1,1,0),(0,0,1),(1,0,1),(0,1,1),(-1,1,1))
def dot(a,x):return sum(t*v for t,v in zip(a,x))
def walls():
 out=set()
 for a,b in combinations(E,2):
    A=tuple(i-j for i,j in zip(a,b))
    for v in range(sum(min(0,i) for i in A)+1,sum(max(0,i) for i in A)):
        h=(*A,-v)
        g=gcd(*h)*(1 if next(z for z in h if z)>0 else -1)
        out.add(tuple(z//g for z in h))
 return sorted(out)
def chambers():
 # Each vertex is stored together with the walls containing it.
 cube={tuple(map(F,(*v,1))):frozenset((j,a) for j,a in enumerate(v)) for v in product(range(2),repeat=3)}
 cells=[cube]
 for i,h in enumerate(walls()):
    new=[]
    for poly in cells:
        z={x:dot(h,x) for x in poly}
        if min(z.values())>=0 or max(z.values())<=0:
            new.append(poly);continue
        pos={x:a for x,a in poly.items() if z[x]>0}
        neg={x:a for x,a in poly.items() if z[x]<0}
        cut={x:a|{i} for x,a in poly.items() if z[x]==0}
        for x in pos:
            for y in neg:
                both=poly[x]&poly[y]
                if len(both)<2:continue
                w=tuple((t*z[x]-s*z[y])/(z[x]-z[y]) for s,t in zip(x,y))
                cut[w]=both|{i}
        if len(cut)<3:raise ValueError('cut')
        new.extend((pos|cut,neg|cut))
    cells=new
 return [tuple(sorted(p)) for p in cells]
def mean(P):
 return tuple(sum(z)/len(P) for z in zip(*P))
def makepoly(P,num):
 center=mean(P)
 pts=sorted([(*e,-(dot(e,center)//1)) for e in E],key=lambda h:dot(h,center))
 pts.append((0,0,0,1))
 def state(z,t,c,d):
    v=[z,c-z,z-d,c+d-z]
    return tuple((a//1,int(a%1<t)) for a in v)
 items=[]
 for h,k in zip(pts,pts[1:]):
    a,b=dot(h,center),dot(k,center)
    if a>=b:raise ValueError('order')
    items.append((tuple(u-v for u,v in zip(k,h)),state((a+b)/2,*center[:3])))
 table=[[num(a,b) for _,b in items] for _,a in items]
 def cost(x,y):
    u=[dot(h,x) for h,_ in items];v=[dot(h,y) for h,_ in items]
    return sum(t*f*e for row,f in zip(table,u) for t,e in zip(row,v))
 return cost
