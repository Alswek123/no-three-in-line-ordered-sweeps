"""Upper certificates for the rank method, using integer arithmetic only.
An interval in time tracks w=0 backwards from t=1. The rank variable is
partitioned into N equal slabs. Only the generator uses this discretization.
On verification a test is defined at all real times and ranks.
"""
from fractions import Fraction as F
from hashlib import sha256

def need(cond):
    if not cond: raise ValueError('certificate failed')

def root(x):
    # The estimate here can be replaced by any starting point.
    r = round(x ** (1/3))
    while (r+1)**3 <= x: r += 1
    while r**3 > x: r -= 1
    need(0 <= r and r**3 <= x < (r+1)**3)
    return r

def bound(k, N=128, T=1600, M=1000000, delta=6, observe=None):
    # All w values are scaled by B. All a values are scaled by M.
    B=M**3
    J,H=k.numerator,k.denominator
    den=N**2*T**2*H
    need(N>0 and T>0 and J>0 and delta>=6)
    w=[0]*N
    digest=sha256()
    for t in range(T,0,-1):
        s=0
        lo=[]
        for v in w:
            r=s+root(v)
            hi=(r**3-s**3)
            lo.append(max(0,min(v,v+(H*B*N*N*T-6*J*t*hi)//den)))
            s=r
        s=0;new=[]
        for v,u in zip(w,lo):
            a=root(u)
            r=s+a
            d=r**3-s**3-delta*B
            # If d is negative the larger time gives the stricter lower bound.
            m=t-(d>=0)
            z=v-((6*J*m*d-H*B*N*N*T)//den)
            need(0<=a and a**3<=min(z,v) and a**3<=2*B)
            need(0<z<=2*B and (not new or z<=new[-1]))
            need((z-v)*den+6*J*m*d>=H*B*N*N*T)
            new.append(z)
            s=r
        if observe is not None: observe(t,w,new)
        w=new
        digest.update((' '.join(map(str,w))+'\n').encode('ascii'))
    return F(sum(w),N*B),digest.hexdigest()
if __name__=='__main__':
    import sys
    for k in map(F,sys.argv[1:]):
        v,d=bound(k)
        print(k,v,float(v),d,flush=True)
