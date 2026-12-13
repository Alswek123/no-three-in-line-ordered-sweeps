"""Numerical fitting only, for symmetric step densities and upper tests."""
from pathlib import Path
from math import gcd
from scipy import sparse
from scipy.optimize import linprog
import numpy as np
import sys
def fit(n,h,cap):
    # n positive half width, square cell width = 1/(2n)
    m=n*(n+1)//2
    x,y=np.indices((2*n,2*n)).reshape(2,-1)
    a,b=abs((2*x+1-2*n))//2,abs(2*y+1-2*n)//2
    u,v=np.maximum(a,b),np.minimum(a,b)
    ids=u*(u+1)//2+v
    obj=np.bincount(ids)/float((2*n)**2)
    mats=[];rhs=[];meta=[]
    for i in range(1,h+1):
        for j in range(0,i+1):
            if gcd(i,j)>1:continue
            if not j:
                A=sparse.coo_matrix((np.ones(len(ids)),(x,ids)),shape=(2*n,m)).tocsr()[n:]/(2*n)
            else:
                hist=sparse.coo_matrix((np.ones(len(ids)),(i*x+j*y,ids)),shape=((i+j)*2*n+1,m)).tocsr()
                A=sum((min(t,i+j-t,j)*hist[(i+j)*n-t:(i+j)*2*n-t] for t in range(1,i+j)))/(i*j*2*n)
            mats.append(A)
            rhs.extend([1+(j==0)]*A.shape[0])
            meta.append((i,j,len(rhs)-A.shape[0],len(rhs)))
    M=sparse.vstack(mats)
    r=linprog(-obj,A_ub=M,b_ub=rhs,bounds=(0,cap),method='highs-ipm',options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9,'ipm_optimality_tolerance':1e-10})
    if not r.success:raise ArithmeticError(r.message)
    print(n,h,cap,round(-r.fun,10),r.x.max(),[(i,j,round(float(-r.ineqlin.marginals[a:b].sum()),6)) for i,j,a,b in meta if r.ineqlin.marginals[a:b].min()<-1e-7],flush=True)
    return r.x
if __name__=='__main__':
    for c in sys.argv[3:]:
        n,h=int(sys.argv[1]),int(sys.argv[2])
        x=fit(n,h,float(c))
        np.savetxt(Path(__file__).with_name(f"search_trial{n}_{h}.dat"),np.maximum(0,np.floor(x*10**8)),fmt='%d')
