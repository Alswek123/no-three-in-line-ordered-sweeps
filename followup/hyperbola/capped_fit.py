"""Fit a cover with a residual charge. Only needed for searching."""
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,identity,hstack
import numpy as np
from pathlib import Path
import sys

def fit(n,cap):
    # piecewise linear A,D on [0,n] and [0,2n]. Unit cells triangulated from center.
    a,b=np.tril_indices(n+1)
    x,y=np.tril_indices(n)
    boundary=(2-(a==n).astype(int)-(a==0).astype(int))*(2-(b==n).astype(int)-(b==0).astype(int))
    weights=np.r_[boundary*(1+(a!=b).astype(int))/(6.*n*n), (1+(x!=y).astype(int))/(3.*n*n)]
    i,j=np.r_[2*a,2*x+1],np.r_[2*b,2*y+1]
    z=np.r_[np.full(n+1,4./n),np.full(2*n+1,2./n)]
    z[[0,n,n+1,-1]]*=.5
    terms=[u//2 for v in (i,j) for u in (v,v+1)] + [n+1+(i+j)//2]*2+[n+1+(i-j)//2]*2
    M=coo_matrix((np.ones(8*len(i))*.5,(np.tile(np.arange(len(i)),8),np.concatenate(terms))),shape=(len(i),len(z))).tocsr()
    r=linprog(np.r_[z,cap*weights],A_ub=-hstack((M,identity(len(i)))),b_ub=-np.ones(len(i)),method='highs',options={'primal_feasibility_tolerance':1e-9, 'dual_feasibility_tolerance':1e-9})
    if not r.success:raise ValueError(r.message)
    v=r.x[:len(z)]
    base=v@z
    res=weights@np.maximum(0,1-M@v)
    print('cover',n,cap,r.fun,base,res,'reaches 1.568 at',(1.568-base)/res,flush=True)
    D=10**10
    k=np.rint(D*v).clip(0).astype('int64')
    path=Path(__file__).parent/f'search_cover{n}_{int(round(cap*1000))}.txt'
    path.write_text(f'{n} {D}\n'+' '.join(map(str,k))+'\n')
    return v
if __name__=='__main__':
    for t in sys.argv[2:]:
        fit(int(sys.argv[1]),float(t))
