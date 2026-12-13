"""Slow, arbitrary-precision spot replay of pivot triangles in fast.cpp.

Usage: python spot.py v60.dat [D N X Y U]
Only a diagnostic. The exhaustive verifier is fast.cpp.
"""
from collections import defaultdict
from fractions import Fraction as Q
from capacity import read
import sys

R=8
UNIT=10**6
LIMIT=8*UNIT

def ceil(a,b):
    if b<=0: raise ArithmeticError("denominator")
    return -(-a//b)

def plane(v):
    x,y,t=v[0]
    a,b,c=v[1]
    h,i,j=v[2]
    a-=x; b-=y; c-=t
    h-=x; i-=y; j-=t
    det=a*i-b*h
    if abs(det)!=1: raise ArithmeticError()
    A=(c*i-b*j)//det
    B=(a*j-c*h)//det
    return A,B,t-A*x-B*y

def time(x,y,D,t):
    i=min(x//D,len(t)-2)
    j=min(y//D,len(t)-2)
    u,v=x-i*D,y-j*D
    tri=[(i,j),(i+1,j+1),(i+int(u>=v),j+int(v>u))]
    a,b,c=plane([(xx,yy,t[xx][yy]) for xx,yy in tri])
    return a*x+b*y+c*D

def faces(v,P,D):
    for i,(x,y,t) in enumerate(v):
        r,s,_=v[(i+1)%3]
        h,k,_=v[(i+2)%3]
        a,b=y-s,r-x
        if a*(h-x)+b*(k-y)>0: a,b=-a,-b
        yield a,b,[a*(D*x-X)+b*(D*y-Y) for X,Y,T in P]
    a,b,c=plane(v)
    yield a,b,[T-a*X-b*Y-c*D for X,Y,T in P]

def partial(bounds,j,N,D):
    cap=[D*R*s for s in (j,j+1) for _ in range(3)]
    chosen=[]
    for sign in (1,-1):
        options=[]
        for a,b,u in bounds:
            a,b=sign*a*N,sign*b
            if min(a+b*j,a+b*(j+1))>0:
                options.append((Q(sum(u),2*a+b*(2*j+1)),a,b,u))
        if not options: return cap
        chosen.append(min(options,key=lambda x:x[0]))
    (_,a,b,u),(_,c,d,v)=chosen
    if all(u[i]*(c+d*s)+v[i]*(a+b*s)<=0 for i in range(3) for s in (j,j+1)):
        return [0]*6
    def value(s,i):
        acc=0
        for _,A,B,U in chosen:
            if U[i]*A*B>0:
                t=Q(2*j+1,2)
                x=U[i]*N*R*(t/(A+B*t)+(s-t)*A/(A+B*t)**2)
            else:
                x=Q(U[i]*N*R*s,A+B*s)
            acc+=ceil(x.numerator,x.denominator)
        return max(0,acc)
    ans=[value(s,i) for s in (j,j+1) for i in range(3)]
    return cap if sum(ans)>sum(cap) else ans

def chart(h,t,D,N,P,reflection):
    k=len(h)
    def f(y):return k-y if reflection else y
    P=[(x,k*D-y if reflection else y,z) for x,y,z in P]
    mn=min(z for _,_,z in P); mx=max(z for _,_,z in P)
    y0=min(y for _,y,_ in P)
    zero=[0]*k
    W=defaultdict(int)
    bins=[[0]*6 for _ in range(N)]
    for x in range(k):
        for y0cell in range(k):
            H=h[x][y0cell]
            if not H: continue
            cell=[(i,f(l),t[i][l]) for i,l in ((x,y0cell),(x+1,y0cell),(x+1,y0cell+1),(x,y0cell+1))]
            y=min(b for a,b,c in cell)
            stamps=[c*D for a,b,c in cell]
            if min(stamps)>=mx: continue
            if (y*D-y0-1)*N<=k*D and (y0-(y+1)*D)*N<=k*D:
                zero[x]=max(zero[x],H)
            if max(stamps)<=mn:
                for i,l,_ in cell: W[i,l]+=H if (i-x)!=(l-y) else -H
                continue
            for j in range(1,N):
                # At fixed positive slope use extremal intercepts over the
                # pivot bounding square. Keep a left endpoint contact.
                x0=min(a for a,b,c in P)
                f0=(y*D-y0-1)*N
                f1=((y+1)*D-y0)*N
                w0=x*D-x0-1
                w1=(x+1)*D-x0
                if max(w1*j,w1*(j+1))<f0: continue
                if w1>0 and w1*(j+1)==f0: continue
                if min(w0*j,w0*(j+1))>f1: continue
                if w0<0 and w0*(j+1)==f1: continue
                for tri in (cell[:3],cell[2:]+cell[:1]):
                    if min(z*D for _,_,z in tri)>=mx:continue
                    vals=partial(list(faces(tri,P,D)),j,N,D)
                    for i,c in enumerate(vals):bins[j][i]+=H*c

    for (x,y),c in W.items():
        if c==0:continue
        a=[x*D-X for X,Y,z in P]
        b=[N*(Y-y*D) for X,Y,z in P]
        A=sum(a);B=sum(b)
        for j in range(1,N):
            mid=A*(2*j+1)+2*B
            if c<0 and (mid<0 or mid==0 and A<=0): continue
            for l in range(6):
                v=a[l%3]*(j+l//3)+b[l%3]
                if c<0 or v>0:bins[j][l]+=R*c*v

    score=[ceil(10*sum(zero),k)**2]*3
    for j in range(1,N):
        V=[ceil(10*val,(j+l//3)*D*k*R) for l,val in enumerate(bins[j])]
        q=[ceil(a*a+a*b+b*b,3)+ceil(max(0,b-a)*b,3*j) for a,b in zip(V,V[3:])]
        if max(V)>2*LIMIT or sum(q)>3*LIMIT**2:q=[LIMIT**2]*3
        score=[a+b for a,b in zip(score,q)]
    return score

def evaluate(field,D,N,x,y,u):
    k,h,t=field
    if not (0<=x<k*D and 0<=y<k*D and u in (0,1)):raise ValueError()
    pts=[(x,y),(x+1,y+1),(x+1-u,y+u)]
    P=[(a,b,time(a,b,D,t)) for a,b in pts]
    score=[0]*3
    for _ in range(2):
        for flip in (False,True):
            score=[a+b for a,b in zip(score,chart(h,t,D,N,P,flip))]
        P=[(y,x,z) for x,y,z in P]
    return max(score)

if __name__=='__main__':
    data=read(sys.argv[1])
    cases=[tuple(map(int,sys.argv[2:]))] if len(sys.argv)>2 else [
        (16,37,15,547,1),(32,67,1003,1391,0),(24,127,1248,1375,1),
        (256,113,10971,11766,0),(16,2304,15,547,1)]
    if len(sys.argv)==2 and data[0]==96:
        cases=[(16,55,126,1392,1),(24,183,568,1968,0),(64,125,3697,5895,1),
               (16,2560,415,1504,0),(1024,16384,26623,96256,0),(16,2560,15,893,1)]
    for case in cases:
        print(*case,evaluate(data,*case),flush=True)
