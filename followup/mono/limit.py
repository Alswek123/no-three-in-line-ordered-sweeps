"""Exact projection obstruction with axial and diagonal price functions."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from ceiling import Q, comb, power, convex_integral, up

from functools import lru_cache
@lru_cache(None)
def translate(n):
    return [(n-2*i,Q(comb(n,i)*(1 if 2*i==n else 2),1<<n)) for i in range(n//2+1)]
def residual(rows,scale,axial,diag):
    n,J=len(rows[0])-1,len(rows)
    R=[[Q(0)]*(n+1) for _ in range(n+1)]
    for j,row in enumerate(rows):
        moment=[Q((j+1)**(l+1)-j**(l+1),(2*J)**(l+1)*(l+1)) for l in range(n+1)]
        for r in range(0,n+1,2):
            for i in range(0,r+1,2):
                h=r-i
                c=sum((-1)**l*comb(h,l)*moment[i+l] for l in range(h+1))
                a=Q(row[r]*comb(r,i),2*scale)*c
                R[i][h]+=a
                R[h][i]+=a
    for r in range(0,n+1,2):
        R[0][r]-=Q(axial[r],scale)
        R[r][0]-=Q(axial[r],scale)
        for i in range(0,r+1,2):
            R[i][r-i]-=Q(2*diag[r]*comb(r,i),scale*(1<<r))
    # Change to products of Chebyshev polynomials, each bounded by one.
    vals={}
    for i,row in enumerate(R):
        for j,c in enumerate(row):
            if not c:continue
            for a,x in translate(i):
                for b,y in translate(j):
                    vals[a,b]=vals.get((a,b),Q())+x*y*c
    return up(sum(map(abs,vals.values())))

def verify(path,M=Q(136,100),depth=8):
    raw=list(map(int,Path(path).read_bytes().split()))
    d,J,S,x,y=raw[:5]
    if min(d,J,S)<1 or len(raw)!=5+(J+2)*(d+1):
        raise ValueError("input dimensions")
    rows=[power(raw[i:i+d+1]) for i in range(5,len(raw),d+1)]
    D,A=rows.pop(),rows.pop()
    E=residual(rows,S,A,D)
    G=up(sum(convex_integral(row,S,depth,True) for row in rows)/(2*J))
    T=[]
    for q,z in [(A,x),(D,y)]:
        r=[-v for v in q]
        r[0]+=z
        T.append(up(convex_integral(r,S,depth,False)))
    L=Q(2*(x+y),S)-4*sum(T)/M-E
    gap=8*M*M*L**3-(Q(355,113)*G)**2
    print('E G H',E,G,T,'potential',L)
    if L<=0 or gap<=Q(117,100000):
        raise ArithmeticError('insufficient separation')
    print('gap > 0.00117')
    print('PASS ordered checkerboard mass limsup <',M)

if __name__=='__main__':
    verify(Path(__file__).with_name("limit.dat"))
