"""Expand or verify a concrete four-direction witness. Standard library by default."""
from collections import Counter
from pathlib import Path
from math import isqrt
import sys
P,N,A,B=10007,38324,9155,4152
FILE=Path(__file__).with_name('example_masks.txt')

def orbits():
    c,d=(A+B)%P,(A-B)%P
    for r in range(1,P):
        x=(A+r)%P;y=(B+pow(r,-1,P))%P
        points=((x,y),((c-y)%P,(c-x)%P),((d+y)%P,(x-d)%P),((c+d-x)%P,(c-d-y)%P))
        if len(set(points))<4 or points[0]!=min(points):continue
        yield points

def tag(points):
    u,v,w,g=points
    def a(z):return z[0]-z[1]
    k=tuple(int(z[0]<N-3*P)+2*int(z[1]<N-3*P) for z in points)
    return k+((a(v)-a(u))//P,(sum(g)-sum(v))//P,(sum(w)-sum(u))//P,(a(g)-a(w))//P)

def fit():
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    masks={}
    for points in orbits():
        key=tag(points)
        if key in masks:continue
        xy=[(h,4*i+j,x+P*i,y+P*j) for h,(x,y) in enumerate(points)
            for i in range(4) for j in range(4) if x+P*i<N and y+P*j<N]
        rows={}
        for k,(_,_,x,y) in enumerate(xy):
            for t,b in enumerate((x,y,x-y,x+y)):
                rows.setdefault((t,b),[]).append(k)
        M=np.zeros((len(rows),len(xy)))
        for i,L in enumerate(rows.values()):M[i,L]=1
        sol=milp(-np.ones(len(xy)),integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(M,-np.inf,2))
        if not sol.success:raise ValueError("MILP")
        m=[0]*4
        for z,(h,a,_,_) in zip(sol.x,xy):
            if z>.5:m[h]|=1<<a
        masks[key]=m
    return masks

def check(masks):
    if any(P%i==0 for i in range(2,isqrt(P)+1)):raise ValueError("not prime")
    xy=[]
    for points in orbits():
        group=masks[tag(points)]
        for (x,y),mask in zip(points,group,strict=True):
            if not 0<=mask<65536:raise ValueError("mask")
            xy.extend((x+i*P,y+j*P) for i in range(4) for j in range(4) if mask>>(4*i+j)&1)
    if len(xy)!=57893 or len(set(xy))!=len(xy):raise ValueError("count")
    if not all(0<=x<N and 0<=y<N and ((x-A)*(y-B))%P==1 for x,y in xy):raise ValueError("grid")
    for a,b in ((1,0),(0,1),(1,-1),(1,1)):
        if max(Counter(a*x+b*y for x,y in xy).values())>2:raise ValueError("forbidden triple")
    print("PASS",len(xy),"distinct points; axial and diagonal directions only")
    for a,b in ((1,-2),(1,2),(2,-1),(2,1)):
        lines={}
        for x,y in xy:
            k=a*x+b*y
            u=lines.setdefault(k,[])
            u.append((x,y))
            if len(u)>=3:
                print("Violating triple for the unrestricted problem:",u,"normal",a,b,"intercept",k)
                return xy
    raise ValueError("no extra-slope conflict found")

if __name__=="__main__":
    if '--fit' in sys.argv:
        masks=fit()
        check(masks)
        out=''.join(' '.join(map(str,(*k,*v)))+'\n' for k,v in sorted(masks.items()))
        path=FILE.with_name('example_masks_trial.txt') if FILE.exists() else FILE
        path.write_text(out)
    else:
        rows=[tuple(map(int,l.split())) for l in FILE.read_text().splitlines()]
        xy=check({row[:8]:row[8:] for row in rows})
        if '--expand' in sys.argv:
            Path('four_directions_only.txt').write_text(''.join(f'{x} {y}\n' for x,y in xy))
