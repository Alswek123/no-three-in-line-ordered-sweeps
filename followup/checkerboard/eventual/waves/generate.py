"""Optional generation of two finite witnesses on odd boards.
Requires numpy, scipy and python-flint. Search only. Verify using boards.py.
"""
from math import gcd
from itertools import product
from pathlib import Path
import warnings

from flint import fmpz_mat, nmod_mat
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix, vstack

from boards import dual, orbit, extras, check_packing, write


def select(M):
    # Select a full-rank square subsystem. All rows will be checked later.
    k, rows = M.shape[1], []
    R,r = nmod_mat(M.T.tolist(),1000000007).rref()
    if k != r:
        raise ArithmeticError(('rank',k,r))
    j = 0
    for i in range(r):
        while R[i,j] == 0:
            j+=1
        rows.append(j)
        j+=1
    return rows


def recover(A,x):
    # The variable is the site mass times the chosen integer cap denominator.
    high = np.where(x >= 1-1e-7)[0]
    free = np.where((x > 1e-7)&(x < 1-1e-7))[0]
    b = A@x
    tight = np.where(np.abs(b-b.round())<1e-8)[0]
    B = A[tight].astype(np.int64)
    rhs = b[tight].round().astype(np.int64)-B[:,high].sum(axis=1).A1
    T = B[:,free].toarray()
    rows = select(T)
    sol = fmpz_mat(T[rows,:].tolist()).solve(fmpz_mat(rhs[rows,None].tolist()))
    nums,d = sol.numer_denom()
    d=int(d)
    z = [0]*len(x)
    for i in high:
        z[i]=d
    for a,i in enumerate(free):
        z[i]=int(nums[a,0])
    return z,d


def generate(n,e,k,seed=0):
    limit = (n-1)//2
    value,H,D = dual(n,e)
    reps = [(i,j) for i in range(limit+1) for j in range(i+1)
            if (i+j)%2 == e and H[i]+H[j]+D[i+j]+D[i-j] == 1]
    s = [(x,y,c) for c,(i,j) in enumerate(reps) for x,y in orbit(i,j)]
    x,y,key = np.array(s,dtype=np.int32).T
    N = len(reps)
    print('candidate orbits',N,flush=True)
    def lines(a,b):
        return a*x+b*y
    def block(lv,rows):
        pos = np.full(n*(n+1)+1,-1,dtype=np.int32)
        pos[rows]=np.arange(len(rows))
        idx = pos[lv]
        ok = (lv>=0)&(idx>=0)
        return coo_matrix((np.ones(int(ok.sum())),(idx[ok],key[ok])),
                          shape=(len(rows),N)).tocsr()
    Ah = block(lines(1,0),list(H))
    Ad = block(lines(1,1),list(D))
    A = vstack([Ah,Ad],format='csr')
    positive = np.array([v>0 for v in [*H.values(),*D.values()]])
    costs = np.random.default_rng(seed).normal(size=N)
    rhs = np.full(A.shape[0],2*k)
    nbase = A.shape[0]
    added=set()
    while True:
        eq = list(np.flatnonzero(positive))
        loose = [i for i,b in enumerate(positive) if not b]+list(range(nbase,A.shape[0]))
        with warnings.catch_warnings():
            warnings.filterwarnings('ignore',category=OptimizeWarning,message='Unrecognized options.*')
            sol = linprog(costs,A_ub=A[loose],b_ub=rhs[loose],A_eq=A[eq],b_eq=rhs[eq],
                          bounds=(0,1),method='highs-ds',
                          options={'threads':1,'primal_feasibility_tolerance':1e-8,
                                   'dual_feasibility_tolerance':1e-8})
        if not sol.success:
            raise ArithmeticError(sol.message)
        v = sol.x
        print('solved',A.shape,sol.nit,len(np.flatnonzero(v>1e-7)),flush=True)
        extra=[]
        for a,b in extras(n,k):
            lv=lines(a,b)
            ok=lv>=0
            bins=np.bincount(lv[ok],weights=v[key[ok]])
            bad=list(map(int,np.where(bins>2*k+1e-7)[0]))
            if bad:
                print('add',a,b,len(bad),max(bins)/(2*k),flush=True)
                for r in bad:
                    if (a,b,r) in added:
                        raise ArithmeticError('repeated row')
                    added.add((a,b,r))
                extra.append(block(lv,bad))
        if not extra:
            break
        A=vstack([A]+extra,format='csr')
        rhs=np.full(A.shape[0],2*k)
    nums,d=recover(A,v)
    weights={p:q for p,q in zip(reps,nums) if q}
    check_packing(n,e,k,d,weights,value)
    write(n,e,k,d,weights,Path(f'board{n}.txt'))


if __name__ == '__main__':
    import sys
    generate(*map(int,sys.argv[1:]))
