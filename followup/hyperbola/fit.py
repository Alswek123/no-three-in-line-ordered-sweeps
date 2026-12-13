"""Optional search only. The proof checker uses no external packages."""
from itertools import combinations
from math import lcm
from pathlib import Path
from time import monotonic
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
import sys

def build(n,m):
    bands=[[(1,0),(0,1)],[(1,1),(1,-1)],[(2,1),(2,-1),(1,2),(1,-2)]][:m]
    forms=[v for g in bands for v in g]
    det=[a*d-b*c for (a,b),(c,d) in combinations(forms,2)]
    L=lcm(*map(abs,det))
    # Fractional parts of the arrangement vertices modulo Z^2.
    points=set()
    for a in range(L):
        for b in range(L):
            if sum((a*c+b*d)%L==0 for c,d in forms)>=2:
                points.add((a,b))
    x,y=np.tril_indices(n+1)
    coords=[]
    for i,j in sorted(points):
        u=x*L+i;v=y*L+j
        ok=(v<=u)&(u<=L*n)
        coords.append((u[ok],v[ok]))
    x,y=[np.concatenate(t) for t in zip(*coords)]
    w=[]; indices=[]; values=[]
    for g in bands:
        last=n*sum(map(abs,g[0]));start=len(w)
        for c,d in g:
            h=np.abs(c*x+d*y)
            a,b=np.divmod(h,L)
            indices.extend([start+a,start+np.minimum(a+1,last)])
            values.extend([1-b/L,b/L])
        cost=np.full(last+1,len(g)*(2 if len(w)==0 else 1)/n)
        cost[0]*=.5;cost[-1]*=.5
        w.extend(cost)
    V=sparse.coo_matrix((np.concatenate(values),(np.tile(np.arange(len(x)),len(values)),np.concatenate(indices))),shape=(len(x),len(w))).tocsr()
    V.eliminate_zeros()
    return np.array(w),V,len(coords[0][0])
def solve(n,m):
    start=monotonic()
    w,V,n0=build(n,m)
    print(n,m,V.shape,flush=True)
    rows=np.arange(n0)
    for i in range(40):
        opt=linprog(w,A_ub=-V[rows],b_ub=-np.ones(len(rows)),method='highs-ds',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
        if not opt.success:raise ValueError(opt.message)
        errors=1.-V@opt.x
        print(i,len(rows),opt.fun,errors.max(),round(monotonic()-start,2),flush=True)
        new=np.where(errors>2e-9)[0]
        if len(new)==0:break
        rows=np.unique(np.concatenate((rows[opt.ineqlin.marginals<-1e-10],new)))
    D=10**10
    weights=np.ceil(D*opt.x/(1-errors.max())).clip(0).astype('int64')+2
    name=Path(__file__).parent/f"search_dual{m}_{n}.txt"
    name.write_text(str(n)+' '+str(m)+' '+str(D)+'\n'+' '.join(map(str,weights))+'\n')
    print(name.name,w@weights/D,flush=True)
if __name__=='__main__': solve(int(sys.argv[1]),int(sys.argv[2]))
