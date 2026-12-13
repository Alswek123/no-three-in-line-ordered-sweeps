"""Additional empirical test of the four-direction model, using SciPy/HiGHS.
Build actual coordinates instead of compatibility masks. Not needed for the proof.
"""
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
from math import lcm
from itertools import product
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from pieces import chambers, mean
from certify import keys, fill

def examples():
    out={}
    for C in chambers():
        t,c,d,_=mean(C)
        p=sorted(set([u%1 for u in (0,t,c,c-t,d,d+t,c+d,c+d-t)]+[F(1)]))
        for i,j in product(range(len(p)-1),repeat=2):
            x=(5*p[i]+2*p[i+1])/7
            y=((7*p[j]+6*p[j+1])/13-d)%1
            V=(c-y)%1,(c-x)%1
            W=(y+d)%1,(x-d)%1
            G=(d+V[1])%1,(V[0]-d)%1
            U=x,y
            def s(u):return u[0]+u[1]
            def a(u):return u[0]-u[1]
            v=(U,V,W,G)
            L=lcm(t.denominator,*(q.denominator for pair in v for q in pair))
            if len(set(v))<4:continue
            key=tuple(int(r<t)+2*int(z<t) for r,z in v)+tuple(map(int,(a(V)-a(U),s(G)-s(V),s(W)-s(U),a(G)-a(W))))
            out.setdefault(key,(L,int(t*L),[(int(z*L),int(r*L)) for z,r in v]))
    return out

def run():
    ex=examples()
    K=keys(chambers())
    if sorted(ex)!=K:raise AssertionError(("key count",len(ex),len(K)))
    for m in (3,4):
        q=fill(m,K,'cache')
        checked=0
        for key in K:
            L,t,points=ex[key]
            n=(m-1)*L+t
            xy=[(x,y) for x0,y0 in points for x in range(x0,n,L) for y in range(y0,n,L)]
            lines=defaultdict(list)
            for i,(x,y) in enumerate(xy):
                for direction,u in enumerate((x,y,x-y,x+y)):
                    lines[direction,u].append(i)
            A=np.zeros((len(lines),len(xy)),dtype=np.int64)
            for i,I in enumerate(lines.values()): A[i,I]=1
            ans=milp(-np.ones(len(xy)),integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(A,-np.inf,2),options={'mip_rel_gap':0.0})
            if not ans.success:raise AssertionError((key,ans.message))
            z=np.rint(ans.x).astype(int)
            if (max(A@z)>2 or min(z)<0 or max(z)>1 or sum(z)!=q[key] or
                    abs(ans.fun+q[key])>1e-6):raise AssertionError((key,sum(z),q[key]))
            checked+=1
        print("width",m,"MILP comparisons and feasibility checks passed:",checked,flush=True)
if __name__=='__main__':run()
