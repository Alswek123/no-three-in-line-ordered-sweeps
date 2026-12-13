"""Arithmetic for the compact orbit argument, standard library only."""
from itertools import combinations, combinations_with_replacement
from fractions import Fraction as F
from pathlib import Path
from math import floor
from functools import lru_cache
from pieces import chambers
import sys,subprocess

def midpoint(a,b):
    return tuple((x+y)/2 for x,y in zip(a,b))
@lru_cache(None)
def cases(P):
    t,c,d,_=P
    pts=sorted(set([w%1 for w in (0,t,c,c-t,d,d+t,c+d,c+d-t)]+[F(1)]))
    items={}
    for a,b in zip(pts,pts[1:]):
        for i,j in zip(pts,pts[1:]):
            # The two independent continuous variables are x and (y+d) mod 1.
            x=(a+b)/2;y=((i+j)/2-d)%1
            U=x,y
            V=(c-y)%1,(c-x)%1
            W=(d+y)%1,(x-d)%1
            G=(c+d-x)%1,(c-d-y)%1
            def need(q):return int(q[0]<t)+2*int(q[1]<t)
            def diff(o,p,s):
                k=p[0]-o[0]+s*(p[1]-o[1])
                if k not in (-1,0,1):raise ValueError('nonintegral shift')
                return int(k)
            k=(need(U),need(V),need(W),need(G),diff(U,V,-1),diff(V,G,1),diff(U,W,1),diff(W,G,-1))
            items[k]=items.get(k,F())+(b-a)*(j-i)
    if sum(items.values())!=1:raise ArithmeticError('partition')
    return items
def keys(polys):
    allkeys=set()
    for P in polys:
        for x,y in combinations_with_replacement(P,2):
            allkeys.update(cases(midpoint(x,y)))
    return sorted(allkeys)
def fill(m,ks,engine):
    if engine=='python':
        from four_orbits import solver
        _,best,count=solver(m)
        print("patterns",count,flush=True)
        return {k:best(*k) for k in ks}
    if engine=='cache':
        name=Path(__file__).with_name(f'scores{m}.txt')
        rows=[tuple(map(int,l.split())) for l in name.read_text().splitlines()]
        if [r[:-1] for r in rows]!=ks:raise ValueError("different keys")
        return {r[:-1]:r[-1] for r in rows}
    data=str(m)+'\n'+''.join(' '.join(map(str,k))+'\n' for k in ks)
    out=subprocess.run([engine],input=data,text=True,capture_output=True,check=True)
    return dict(zip(ks,map(int,out.stdout.split()),strict=True))
